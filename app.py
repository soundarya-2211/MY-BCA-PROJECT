from dotenv import load_dotenv
load_dotenv()
import os
import json
import random
import secrets
import hashlib
import hmac
import smtplib
import uuid
import re
import time
import traceback
import razorpay
from datetime import datetime, date, timedelta
from email.message import EmailMessage
from functools import wraps
from flask import (
    Flask, render_template, request, redirect, url_for, flash,
    session, abort, jsonify
)
from werkzeug.security import generate_password_hash, check_password_hash

from config import Config
from database import get_db_connection, init_db

app = Flask(__name__)
app.config.from_object(Config)

RAZORPAY_KEY_ID = os.environ.get('RAZORPAY_KEY_ID')
RAZORPAY_KEY_SECRET = os.environ.get('RAZORPAY_KEY_SECRET')
razorpay_client = (
    razorpay.Client(auth=(RAZORPAY_KEY_ID, RAZORPAY_KEY_SECRET))
    if RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET
    else None
)

BOOKING_BUFFER = timedelta(hours=1)
PASSWORD_RESET_OTP_TTL = 10 * 60

def parse_date(value):
    if isinstance(value, datetime):
        return value.date()
    if isinstance(value, date):
        return value
    if not isinstance(value, str) or not value.strip():
        return None
    value = value.strip()
    try:
        return datetime.fromisoformat(value.replace('Z', '+00:00')).date()
    except ValueError:
        try:
            return date.fromisoformat(value)
        except ValueError:
            return None

def password_reset_otp_digest(otp):
    return hmac.new(
        app.config['SECRET_KEY'].encode('utf-8'),
        otp.encode('utf-8'),
        hashlib.sha256
    ).hexdigest()

def send_password_reset_otp(email, otp):
    print("Trying to send OTP to:", email, flush=True)
    print("MAIL_SERVER:", app.config['MAIL_SERVER'], flush=True)
    mail_username = app.config.get('MAIL_USERNAME')
    mail_password = app.config.get('MAIL_PASSWORD')
    mail_sender = app.config.get('MAIL_DEFAULT_SENDER')
    if not mail_username or not mail_password or not mail_sender:
        raise RuntimeError(
            'Gmail SMTP is not configured. Set MAIL_USERNAME, MAIL_PASSWORD, '
            'and MAIL_DEFAULT_SENDER environment variables.'
        )
    if not app.config.get('MAIL_USE_TLS'):
        raise RuntimeError('Gmail SMTP requires MAIL_USE_TLS=true on port 587.')

    message = EmailMessage()
    message['Subject'] = 'RentalHub Password Reset OTP'
    message['From'] = mail_sender
    message['To'] = email
    message.set_content(f'Your OTP is {otp}. Valid for 10 minutes.')

    try:
        with smtplib.SMTP(
            app.config['MAIL_SERVER'],
            app.config['MAIL_PORT'],
            timeout=20
        ) as server:
            server.ehlo()
            server.starttls()
            server.ehlo()
            server.login(mail_username, mail_password)
            server.send_message(message)
    except Exception:
        print("Failed to send password reset OTP. Full exception:", flush=True)
        traceback.print_exc()
        raise

def booking_datetime(date_value, time_value):
    return datetime.fromisoformat(f"{date_value}T{time_value or '10:00'}")

def has_booking_conflict(conn, vehicle_id, start_datetime, end_datetime, exclude_id=None):
    query = '''
        SELECT id, pickup_date, pickup_time, return_date, return_time
        FROM bookings
        WHERE vehicle_id = ? AND status IN (
            'pending_payment', 'confirmed', 'active', 'return_requested'
        )
    '''
    params = [vehicle_id]
    if exclude_id is not None:
        query += ' AND id != ?'
        params.append(exclude_id)
    for booking in conn.execute(query, params).fetchall():
        booked_start = booking_datetime(booking['pickup_date'], booking['pickup_time'])
        booked_end = booking_datetime(booking['return_date'], booking['return_time'])
        if start_datetime < booked_end + BOOKING_BUFFER and end_datetime > booked_start:
            return True
    return False

CITY_COORDS = {
    'jigani': [77.62, 12.78],
    'bangalore': [77.5946, 12.9716],
    'bengaluru': [77.5946, 12.9716],
    'chennai': [80.2707, 13.0827],
    'mumbai': [72.8777, 19.0760],
    'delhi': [77.2090, 28.6139],
    'hyderabad': [78.4867, 17.3850],
    'kolkata': [88.3639, 22.5726],
    'pune': [73.8567, 18.5204],
}

# Ensure upload directories exist
os.makedirs(Config.DOCUMENTS_FOLDER, exist_ok=True)
os.makedirs(Config.VEHICLES_FOLDER, exist_ok=True)
os.makedirs(Config.RETURNS_FOLDER, exist_ok=True)

# -------------------------------------------------------------
# Template Filters & Context Processors
# -------------------------------------------------------------
@app.template_filter('inr')
def format_inr(value):
    try:
        val = float(value)
        return f"₹{val:,.2f}"
    except (ValueError, TypeError):
        return f"₹{value}"

@app.template_filter('from_json')
def from_json_filter(value):
    if not value:
        return []
    try:
        return json.loads(value)
    except Exception:
        return [value]

@app.context_processor
def inject_user_and_now():
    user = None
    if 'user_id' in session:
        conn = get_db_connection()
        user = conn.execute("SELECT * FROM users WHERE id = ?", (session['user_id'],)).fetchone()
        conn.close()
    return {
        'current_user': user,
        'today_date': date.today().strftime('%Y-%m-%d'),
        'current_year': datetime.now().year
    }

# -------------------------------------------------------------
# Auth & KYC Helpers
# -------------------------------------------------------------
def login_required(role=None):
    def decorator(f):
        @wraps(f)
        def decorated_function(*args, **kwargs):
            if 'user_id' not in session:
                flash("Please log in to access this page.", "warning")
                target_role = role if role else 'customer'
                return redirect(url_for('login', role=target_role))
            
            user_role = session.get('user_role')
            if role and user_role != role:
                # Allow admin access to moderation areas
                if user_role != 'admin':
                    flash("You do not have authorization to view that portal.", "danger")
                    return redirect(url_for('index'))
            
            # Check KYC status for customers and owners
            if user_role in ['customer', 'owner']:
                conn = get_db_connection()
                user = conn.execute("SELECT kyc_status FROM users WHERE id = ?", (session['user_id'],)).fetchone()
                conn.close()
                if user and user['kyc_status'] != 'approved':
                    return redirect(url_for('kyc_status'))
            
            return f(*args, **kwargs)
        return decorated_function
    return decorator

def allowed_file(filename):
    return '.' in filename and filename.rsplit('.', 1)[1].lower() in Config.ALLOWED_EXTENSIONS

def save_file(file, target_dir):
    if file and file.filename and allowed_file(file.filename):
        ext = file.filename.rsplit('.', 1)[1].lower()
        unique_name = f"{uuid.uuid4().hex[:12]}.{ext}"
        filepath = os.path.join(target_dir, unique_name)
        file.save(filepath)
        return unique_name
    return None

def seed_demo_users():
    demo_users = [
        ('customer', 'Demo Customer', 'customer@rentalhub.com', 'Customer@123', 'approved'),
        ('owner', 'Demo Owner', 'owner@rentalhub.com', 'Owner@123', 'approved'),
        ('owner', 'Rajesh Kumar', 'owner1@rentalhub.com', 'owner123', 'approved'),
        ('owner', 'Amit Patel', 'owner2@rentalhub.com', 'owner123', 'approved'),
        ('admin', 'Demo Admin', 'admin@rentalhub.com', 'Admin@123', 'approved'),
        ('customer', 'Rahul Demo', 'rahul@example.com', 'Rahul@123', 'pending'),
    ]
    conn = get_db_connection()
    try:
        for role, name, email, password, kyc_status in demo_users:
            conn.execute('''
                INSERT INTO users (role, name, email, password_hash, kyc_status)
                VALUES (?, ?, ?, ?, ?)
                ON CONFLICT(email) DO UPDATE SET
                    role = excluded.role,
                    name = excluded.name,
                    password_hash = excluded.password_hash,
                    kyc_status = excluded.kyc_status
            ''', (role, name, email, generate_password_hash(password), kyc_status))
        conn.commit()
    finally:
        conn.close()

def seed_vehicles():
    fleet_seed_version = 'distinct-six-hub-fleet-v1'
    fleet_by_city = {
        'Bangalore': [
            ('Honda', 'CB350', 1972, 'Bike', 'Manual', 'Petrol', 2, 850, 2500, 'honda_cb350.jpg',
             'A classic Honda roadster for relaxed city rides and short weekend trips.'),
            ('TVS', 'Apache RTR 160', 2013, 'Bike', 'Manual', 'Petrol', 2, 700, 2000, 'tvs_apache_rtr_160.jpg',
             'A compact street motorcycle suited to everyday commuting and nimble urban trips.'),
            ('Royal Enfield', 'Classic 350', 2017, 'Bike', 'Manual', 'Petrol', 2, 1100, 3000, 'royal_enfield_classic_350.jpg',
             'A retro-styled road motorcycle for steady city travel and leisurely rides.'),
            ('Maruti Suzuki', 'Swift', 2020, 'Hatchback', 'Manual', 'Petrol', 5, 2200, 5000, 'maruti_swift.jpg',
             'A compact hatchback for city errands, commuting, and easy parking.'),
            ('Hyundai', 'i20', 2023, 'Hatchback', 'Automatic', 'Petrol', 5, 2800, 6000, 'hyundai_i20.jpg',
             'A premium compact hatchback with a comfortable cabin for daily urban driving.'),
            ('Tata', 'Nexon', 2023, 'SUV', 'Automatic', 'Petrol', 5, 3400, 7000, 'tata_nexon.jpg',
             'A compact SUV with a raised driving position for city use and weekend journeys.'),
        ],
        'Mumbai': [
            ('Bajaj', 'Pulsar NS200', 2023, 'Bike', 'Manual', 'Petrol', 2, 950, 2500, 'bajaj_pulsar_ns200.jpg',
             'A sporty street motorcycle for confident commuting and longer urban rides.'),
            ('Yamaha', 'YZF-R15', 2019, 'Bike', 'Manual', 'Petrol', 2, 1000, 3000, 'yamaha_yzf_r15.jpg',
             'A fully faired sport motorcycle for riders who want a focused, compact ride.'),
            ('KTM', 'Duke 390', 2018, 'Bike', 'Manual', 'Petrol', 2, 1500, 4000, 'ktm_duke_390.jpg',
             'A performance-oriented naked motorcycle for responsive city and highway rides.'),
            ('Kia', 'Seltos', 2022, 'SUV', 'Automatic', 'Petrol', 5, 3800, 8000, 'kia_seltos.jpg',
             'A compact SUV with a roomy cabin for city travel and out-of-town drives.'),
            ('Mahindra', 'Thar', 2011, 'SUV', 'Manual', 'Diesel', 4, 4500, 10000, 'mahindra_thar.jpg',
             'A rugged four-wheel-drive SUV suited to adventurous road trips and open routes.'),
            ('Toyota', 'Innova Crysta', 2018, 'SUV', 'Manual', 'Diesel', 7, 5000, 10000, 'toyota_innova_crysta.jpg',
             'A spacious seven-seat people mover for family travel and group journeys.'),
        ],
        'Delhi': [
            ('Suzuki', 'Gixxer SF 250', 2021, 'Bike', 'Manual', 'Petrol', 2, 1100, 3000, 'suzuki_gixxer_sf_250.jpg',
             'A faired quarter-litre motorcycle for comfortable city travel and open-road rides.'),
            ('Honda', 'Activa 6G', 2020, 'Bike', 'Automatic', 'Petrol', 2, 550, 1500, 'honda_activa_6g.jpg',
             'An easy-to-ride automatic scooter for short commutes and everyday errands.'),
            ('TVS', 'Jupiter', 2020, 'Bike', 'Automatic', 'Petrol', 2, 550, 1500, 'tvs_jupiter.jpg',
             'A practical automatic scooter for convenient local trips and city commuting.'),
            ('Honda', 'City', 2022, 'Sedan', 'Automatic', 'Petrol', 5, 3200, 7000, 'honda_city.jpg',
             'A comfortable sedan for business travel, daily driving, and longer highway trips.'),
            ('Hyundai', 'Verna', 2012, 'Sedan', 'Manual', 'Petrol', 5, 2400, 5000, 'hyundai_verna.jpg',
             'A mid-size sedan with a comfortable layout for commuting and intercity drives.'),
            ('Hyundai', 'Creta', 2015, 'SUV', 'Automatic', 'Petrol', 5, 3500, 7500, 'hyundai_creta.jpg',
             'A compact SUV with a raised seating position for city driving and weekend travel.'),
        ],
        'Hyderabad': [
            ('Hero', 'Splendor Plus', 2007, 'Bike', 'Manual', 'Petrol', 2, 500, 1500, 'hero_splendor_plus.jpg',
             'A lightweight commuter motorcycle for economical everyday trips around the city.'),
            ('Royal Enfield', 'Himalayan', 2020, 'Bike', 'Manual', 'Petrol', 2, 1300, 3500, 'royal_enfield_himalayan.jpg',
             'An adventure-touring motorcycle built for longer routes and varied road conditions.'),
            ('Yamaha', 'MT-15', 2018, 'Bike', 'Manual', 'Petrol', 2, 950, 2500, 'yamaha_mt_15.jpg',
             'A lightweight naked motorcycle for agile urban riding and weekend outings.'),
            ('Maruti Suzuki', 'Baleno', 2019, 'Hatchback', 'Manual', 'Petrol', 5, 2100, 5000, 'maruti_baleno.jpg',
             'A roomy hatchback for everyday city driving and practical weekend journeys.'),
            ('Tata', 'Punch', 2021, 'SUV', 'Manual', 'Petrol', 5, 2500, 5500, 'tata_punch.png',
             'A compact urban SUV with a high seating position for daily use around town.'),
            ('Toyota', 'Fortuner', 2018, 'SUV', 'Automatic', 'Diesel', 7, 6500, 12000, 'toyota_fortuner.jpg',
             'A full-size seven-seat SUV for group travel, highway journeys, and family trips.'),
        ],
        'Chennai': [
            ('Honda', 'CBR250R', 2011, 'Bike', 'Manual', 'Petrol', 2, 950, 2500, 'honda_cbr250r.jpg',
             'A faired sport motorcycle for solo commuting and relaxed open-road rides.'),
            ('Bajaj', 'Avenger 220', 2018, 'Bike', 'Manual', 'Petrol', 2, 800, 2000, 'bajaj_avenger_220.jpg',
             'A low-slung cruiser motorcycle for relaxed city rides and weekend touring.'),
            ('Bajaj', 'Dominar 400', 2017, 'Bike', 'Manual', 'Petrol', 2, 1400, 3500, 'bajaj_dominar_400.jpg',
             'A powerful touring-oriented motorcycle for longer rides and open highways.'),
            ('Mahindra', 'XUV700', 2021, 'SUV', 'Automatic', 'Diesel', 7, 5500, 11000, 'mahindra_xuv700.png',
             'A spacious seven-seat SUV for family holidays and longer group journeys.'),
            ('Kia', 'Sonet', 2021, 'SUV', 'Automatic', 'Petrol', 5, 3000, 6500, 'kia_sonet.jpg',
             'A compact SUV for comfortable city driving and short weekend trips.'),
            ('Honda', 'Amaze', 2024, 'Sedan', 'Automatic', 'Petrol', 5, 2300, 5000, 'honda_amaze.png',
             'A compact sedan with a practical cabin for everyday commuting and city errands.'),
        ],
        'Jigani': [
            ('Hero', 'XPulse 200', 2021, 'Bike', 'Manual', 'Petrol', 2, 900, 2500, 'hero_xpulse_200.png',
             'A dual-purpose adventure motorcycle for city travel and rougher weekend routes.'),
            ('Suzuki', 'Access 125', 2023, 'Bike', 'Automatic', 'Petrol', 2, 600, 1500, 'suzuki_access_125.jpg',
             'A convenient automatic scooter for local commutes and short daily journeys.'),
            ('Kawasaki', 'Ninja 300', 2015, 'Bike', 'Manual', 'Petrol', 2, 1400, 3500, 'kawasaki_ninja_300.jpg',
             'A fully faired sport motorcycle for city rides and open-road touring.'),
            ('Maruti Suzuki', 'Dzire', 2012, 'Sedan', 'Manual', 'Petrol', 5, 2000, 4500, 'maruti_dzire.jpg',
             'A compact sedan with a practical boot for city travel and airport runs.'),
            ('Tata', 'Tiago', 2022, 'Hatchback', 'Manual', 'Petrol', 5, 1_800, 4000, 'tata_tiago.jpg',
             'A compact hatchback for economical commuting and easy everyday city driving.'),
            ('Toyota', 'Glanza', 2019, 'Hatchback', 'Manual', 'Petrol', 5, 2100, 5000, 'toyota_glanza.jpg',
             'A compact hatchback for practical city use and comfortable short trips.'),
        ],
    }

    conn = get_db_connection()
    try:
        conn.execute('BEGIN IMMEDIATE')
        current_seed = conn.execute(
            "SELECT value FROM app_metadata WHERE key = 'fleet_seed_version'"
        ).fetchone()
        owner_assignment = conn.execute(
            "SELECT value FROM app_metadata WHERE key = 'demo_vehicle_owner_assignment'"
        ).fetchone()
        if not owner_assignment:
            owners = conn.execute(
                "SELECT id FROM users WHERE email IN (?, ?) AND role = 'owner'",
                ('owner1@rentalhub.com', 'owner2@rentalhub.com'),
            ).fetchall()
            admin_ids = [
                row['id'] for row in conn.execute(
                    "SELECT id FROM users WHERE role = 'admin'"
                ).fetchall()
            ]
            if len(owners) != 2:
                raise RuntimeError('Cannot assign demo vehicles because demo owners are missing.')
            owner_ids = [owner['id'] for owner in owners]
            if admin_ids:
                placeholders = ', '.join('?' for _ in admin_ids)
                admin_owned_vehicles = conn.execute(
                    f'SELECT id FROM vehicles WHERE owner_id IN ({placeholders})',
                    admin_ids,
                ).fetchall()
                for vehicle in admin_owned_vehicles:
                    conn.execute(
                        'UPDATE vehicles SET owner_id = ? WHERE id = ?',
                        (random.choice(owner_ids), vehicle['id']),
                    )
            conn.execute(
                "INSERT INTO app_metadata (key, value) VALUES ('demo_vehicle_owner_assignment', 'v1')"
            )

        if current_seed and current_seed['value'] == fleet_seed_version:
            conn.commit()
            return

        owners = conn.execute(
            "SELECT id FROM users WHERE email IN (?, ?) AND role = 'owner'",
            ('owner1@rentalhub.com', 'owner2@rentalhub.com'),
        ).fetchall()
        if len(owners) != 2:
            raise RuntimeError('Cannot seed the vehicle fleet because demo owners are missing.')
        owner_ids = [owner['id'] for owner in owners]

        with open(os.path.join(Config.VEHICLES_FOLDER, 'image_credits.json'), encoding='utf-8') as credits_file:
            image_credits = json.load(credits_file)

        conn.execute("UPDATE vehicles SET status = 'inactive', admin_approved = 0")
        for city, vehicles in fleet_by_city.items():
            for (
                brand, model, year, category, transmission, fuel_type, seats,
                daily_rate, deposit, image_filename, summary,
            ) in vehicles:
                image_path = os.path.join(Config.VEHICLES_FOLDER, image_filename)
                if not os.path.isfile(image_path):
                    raise FileNotFoundError(f'Vehicle photo is missing: {image_path}')
                image_data = image_credits.get(image_filename)
                if not image_data:
                    raise ValueError(f'Vehicle photo attribution is missing: {image_filename}')

                image_url = f'/static/uploads/vehicles/{image_filename}'
                image_credit = f"Photo by {image_data['artist']} ({image_data['license']})"
                description = (
                    f'{summary} The listing photo shows a {brand} {model}. '
                    f'Pickup is at the {city} hub. Choose your dates to review the rental total and book.'
                )
                features = ', '.join((
                    category,
                    f'{transmission} transmission',
                    f'{fuel_type} fuel',
                    f'{seats}-seat layout',
                ))
                conn.execute('''
                    INSERT INTO vehicles (
                        owner_id, title, brand, model, year, category, transmission,
                        fuel_type, seating_capacity, daily_rate, security_deposit,
                        city, pickup_location, description, features, primary_image,
                        gallery_images, image_credit, image_source_url, status, admin_approved
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'available', 1)
                ''', (
                    random.choice(owner_ids), f'{brand} {model}', brand, model, year, category,
                    transmission, fuel_type, seats, daily_rate, deposit, city,
                    f'{city} Rental Hub', description, features, image_url,
                    json.dumps([image_url]), image_credit, image_data['source_url'],
                ))
        conn.execute(
            "INSERT INTO app_metadata (key, value) VALUES ('fleet_seed_version', ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (fleet_seed_version,),
        )
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()

# -------------------------------------------------------------
# Public & Vehicle Catalog Routes
# -------------------------------------------------------------
@app.route('/')
def index():
    conn = get_db_connection()
    # Show the complete approved fleet on the homepage.
    featured_vehicles = conn.execute('''
        SELECT v.*, u.name as owner_name,
               (SELECT COUNT(*) FROM reviews WHERE vehicle_id = v.id) as review_count,
               (SELECT AVG(rating) FROM reviews WHERE vehicle_id = v.id) as avg_rating
        FROM vehicles v
        JOIN users u ON v.owner_id = u.id
        WHERE v.admin_approved = 1 AND v.status != 'inactive' AND v.status != 'booked'
        ORDER BY CASE WHEN v.status = 'available' THEN 1 ELSE 2 END, v.id DESC
    ''').fetchall()

    # Metrics for hero
    stats = {
        'total_vehicles': conn.execute(
            "SELECT COUNT(*) FROM vehicles WHERE admin_approved = 1 AND status != 'inactive' AND status != 'booked'"
        ).fetchone()[0],
        'total_bookings': conn.execute("SELECT COUNT(*) FROM bookings WHERE status = 'confirmed'").fetchone()[0],
        'cities': conn.execute(
            "SELECT COUNT(DISTINCT city) FROM vehicles WHERE admin_approved = 1 AND status != 'inactive' AND status != 'booked'"
        ).fetchone()[0],
    }
    conn.close()
    return render_template('index.html', featured_vehicles=featured_vehicles, stats=stats)

@app.route('/vehicles')
def vehicles_list():
    category = request.args.get('category', '').strip()
    city = request.args.get('city', '').strip()
    fuel = request.args.get('fuel', '').strip()
    transmission = request.args.get('transmission', '').strip()
    search = request.args.get('search', '').strip()
    max_price = request.args.get('max_price', '')

    query = '''
        SELECT v.*, u.name as owner_name,
               (SELECT COUNT(*) FROM reviews WHERE vehicle_id = v.id) as review_count,
               (SELECT AVG(rating) FROM reviews WHERE vehicle_id = v.id) as avg_rating
        FROM vehicles v
        JOIN users u ON v.owner_id = u.id
        WHERE v.admin_approved = 1 AND v.status != 'inactive' AND v.status != 'booked'
    '''
    params = []

    if category:
        query += " AND v.category = ?"
        params.append(category)
    if city:
        query += " AND LOWER(v.city) LIKE LOWER(?)"
        params.append(f"%{city}%")
    if fuel:
        query += " AND v.fuel_type = ?"
        params.append(fuel)
    if transmission:
        query += " AND v.transmission = ?"
        params.append(transmission)
    if search:
        query += " AND (LOWER(v.title) LIKE LOWER(?) OR LOWER(v.brand) LIKE LOWER(?) OR LOWER(v.model) LIKE LOWER(?))"
        term = f"%{search}%"
        params.extend([term, term, term])
    if max_price:
        try:
            query += " AND v.daily_rate <= ?"
            params.append(float(max_price))
        except ValueError:
            pass

    query += " ORDER BY CASE WHEN v.status = 'available' THEN 1 ELSE 2 END, v.id DESC"

    conn = get_db_connection()
    raw_vehicles = conn.execute(query, params).fetchall()

    # Available cities for filter dropdown
    cities = [
        r['city'] for r in conn.execute(
            "SELECT DISTINCT city FROM vehicles WHERE admin_approved = 1 AND status != 'inactive' AND status != 'booked'"
        ).fetchall()
    ]

    today_str = date.today().isoformat()
    vehicles = []
    for v in raw_vehicles:
        v_dict = dict(v)
        last = conn.execute(
            """SELECT return_date FROM bookings
               WHERE vehicle_id = ? AND status IN ('confirmed', 'active', 'return_requested')
                 AND return_date >= ? ORDER BY return_date DESC LIMIT 1""",
            (v['id'], today_str)
        ).fetchone()
        if last and last['return_date']:
            try:
                end_d = datetime.strptime(last['return_date'], '%Y-%m-%d').date()
                v_dict['next_available_date'] = end_d + timedelta(days=1)
            except Exception:
                v_dict['next_available_date'] = None
        else:
            v_dict['next_available_date'] = None
        vehicles.append(v_dict)

    conn.close()

    return render_template('vehicles/list.html',
                           vehicles=vehicles,
                           selected_category=category,
                           selected_city=city,
                           selected_fuel=fuel,
                           selected_transmission=transmission,
                           search=search,
                           max_price=max_price,
                           cities=cities)

@app.route('/api/vehicles/<int:vehicle_id>/availability')
def vehicle_availability(vehicle_id):
    conn = get_db_connection()
    vehicle = conn.execute(
        'SELECT id, title, status FROM vehicles WHERE id = ?',
        (vehicle_id,)
    ).fetchone()
    if not vehicle:
        conn.close()
        return jsonify({'error': 'Vehicle not found.'}), 404

    now = datetime.now().replace(second=0, microsecond=0)
    horizon = now + timedelta(days=30)
    rows = conn.execute('''
        SELECT id, booking_code, pickup_date, pickup_time, return_date, return_time, status
        FROM bookings
        WHERE vehicle_id = ?
          AND status IN ('pending_payment', 'confirmed', 'active', 'return_requested')
        ORDER BY pickup_date, pickup_time, id
    ''', (vehicle_id,)).fetchall()
    conn.close()

    bookings = []
    for row in rows:
        start = booking_datetime(row['pickup_date'], row['pickup_time'])
        end = booking_datetime(row['return_date'], row['return_time'])
        if end >= now:
            bookings.append({
                'id': row['id'],
                'booking_code': row['booking_code'],
                'start': start.isoformat(timespec='minutes'),
                'end': end.isoformat(timespec='minutes'),
                'status': row['status'],
                '_start': start,
                '_end': end,
            })

    slots = []
    cursor = now
    for booking in bookings:
        booked_start = booking['_start']
        booked_end = booking['_end']
        if booked_start >= horizon:
            break
        if booked_start > cursor:
            gap_end = min(booked_start, horizon)
            if gap_end > cursor:
                slots.append({
                    'start': cursor.isoformat(timespec='minutes'),
                    'end': gap_end.isoformat(timespec='minutes'),
                })
        cursor = max(cursor, booked_end + BOOKING_BUFFER)
        if cursor >= horizon:
            break
    if cursor < horizon:
        slots.append({
            'start': cursor.isoformat(timespec='minutes'),
            'end': horizon.isoformat(timespec='minutes'),
        })

    for booking in bookings:
        del booking['_start']
        del booking['_end']

    return jsonify({
        'vehicle_id': vehicle['id'],
        'vehicle_title': vehicle['title'],
        'status': vehicle['status'],
        'next_available': slots[0]['start'] if slots else None,
        'bookings': bookings,
        'slots': slots,
    })

@app.route('/vehicles/<int:vehicle_id>')
def vehicle_detail(vehicle_id):
    conn = get_db_connection()
    vehicle = conn.execute('''
        SELECT v.*, u.name as owner_name, u.email as owner_email, u.phone as owner_phone, u.kyc_status as owner_kyc
        FROM vehicles v
        JOIN users u ON v.owner_id = u.id
        WHERE v.id = ?
    ''', (vehicle_id,)).fetchone()

    if not vehicle:
        conn.close()
        flash("Vehicle not found.", "danger")
        return redirect(url_for('vehicles_list'))

    conn.execute(
        'UPDATE vehicles SET view_count = view_count + 1 WHERE id = ?',
        (vehicle_id,)
    )
    conn.commit()
    vehicle = conn.execute('''
        SELECT v.*, u.name as owner_name, u.email as owner_email,
               u.phone as owner_phone, u.kyc_status as owner_kyc
        FROM vehicles v
        JOIN users u ON v.owner_id = u.id
        WHERE v.id = ?
    ''', (vehicle_id,)).fetchone()

    # Fetch reviews
    reviews = conn.execute('''
        SELECT r.*, u.name as customer_name
        FROM reviews r
        JOIN users u ON r.customer_id = u.id
        WHERE r.vehicle_id = ?
        ORDER BY r.created_at DESC
    ''', (vehicle_id,)).fetchall()

    # Check active booking for this vehicle
    active_booking = conn.execute('''
        SELECT pickup_date, return_date FROM bookings
        WHERE vehicle_id = ? AND status IN ('confirmed', 'active', 'return_requested')
        ORDER BY return_date DESC LIMIT 1
    ''', (vehicle_id,)).fetchone()

    conn.close()

    # Parse gallery images
    gallery = []
    if vehicle['gallery_images']:
        try:
            gallery = json.loads(vehicle['gallery_images'])
        except Exception:
            gallery = [vehicle['gallery_images']]
    if not gallery:
        gallery = [vehicle['primary_image']]

    features = [f.strip() for f in (vehicle['features'] or '').split(',') if f.strip()]

    return render_template('vehicles/detail.html',
                           vehicle=vehicle,
                           gallery=gallery,
                           features=features,
                           reviews=reviews,
                           active_booking=active_booking)

# -------------------------------------------------------------
# Authentication & KYC Routes
# -------------------------------------------------------------
@app.route('/login', methods=['GET', 'POST'])
def login():
    role = request.args.get('role', 'customer')
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        selected_role = request.form.get('role', 'customer')

        conn = get_db_connection()
        user = conn.execute("SELECT * FROM users WHERE LOWER(email) = ?", (email,)).fetchone()
        conn.close()

        if user and check_password_hash(user['password_hash'], password):
            # Check role match
            if user['role'] != selected_role:
                flash(f"Account exists, but it is registered as an '{user['role'].capitalize()}'. Please select the {user['role'].capitalize()} tab.", "warning")
                return redirect(url_for('login', role=user['role']))

            session['user_id'] = user['id']
            session['user_name'] = user['name']
            session['user_role'] = user['role']
            session['user_email'] = user['email']

            flash(f"Welcome back, {user['name']}!", "success")

            # Route depending on role and KYC status
            if user['role'] == 'admin':
                return redirect(url_for('admin_dashboard'))
            elif user['kyc_status'] != 'approved':
                return redirect(url_for('kyc_status'))
            elif user['role'] == 'owner':
                return redirect(url_for('owner_dashboard'))
            else:
                return redirect(url_for('customer_dashboard'))
        else:
            flash("Invalid email or password. Please try again.", "danger")

    return render_template('auth/login.html', active_role=role)

@app.route('/login/<role>')
def role_login(role):
    if role not in ['customer', 'owner', 'admin']:
        role = 'customer'
    return redirect(url_for('login', role=role))

@app.route('/forgot-password', methods=['GET', 'POST'])
def forgot_password():
    print(f"Forgot password page requested ({request.method})", flush=True)
    role = request.values.get('role', 'customer')
    if role not in ['customer', 'owner', 'admin']:
        role = 'customer'

    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        print("Forgot password request for:", email, flush=True)
        if not re.fullmatch(r'[^@\s]+@[^@\s]+\.[^@\s]+', email):
            flash('Enter a valid email address.', 'danger')
            return render_template('auth/forgot_password.html', email=email, role=role)

        conn = get_db_connection()
        user = conn.execute(
            'SELECT email FROM users WHERE LOWER(email) = ?', (email,)
        ).fetchone()
        conn.close()

        session['reset_email'] = user['email'] if user else email
        session.pop('reset_otp_digest', None)
        session.pop('reset_expires_at', None)
        session.pop('reset_verified', None)
        print("Account found for reset email:", bool(user), flush=True)
        print("reset_email saved in session:", session.get('reset_email'), flush=True)
        if user:
            otp = f"{secrets.randbelow(900000) + 100000:06d}"
            try:
                send_password_reset_otp(session['reset_email'], otp)
            except Exception as error:
                print(f"Failed to send password reset OTP to {email}: {error}", flush=True)
                app.logger.exception("Failed to send password reset OTP to %s", email)
            else:
                session['reset_otp_digest'] = password_reset_otp_digest(otp)
                session['reset_expires_at'] = time.time() + PASSWORD_RESET_OTP_TTL
                print(
                    "OTP session state saved:",
                    bool(session.get('reset_otp_digest')),
                    "expires_at:",
                    bool(session.get('reset_expires_at')),
                    flush=True
                )

        flash('OTP sent to your email if account exists.', 'success')
        return redirect(url_for('verify_otp'))

    return render_template('auth/forgot_password.html', email='', role=role)

@app.route('/verify-otp', methods=['GET', 'POST'])
def verify_otp():
    email = session.get('reset_email')
    print("Verify OTP session email:", email, flush=True)
    print(
        "OTP digest present in session:",
        bool(session.get('reset_otp_digest')),
        flush=True
    )
    if not email:
        flash('Request a password reset OTP first.', 'warning')
        return redirect(url_for('forgot_password'))

    expires_at = session.get('reset_expires_at')
    if expires_at and time.time() >= expires_at:
        session.pop('reset_otp_digest', None)
        session.pop('reset_expires_at', None)
        session.pop('reset_verified', None)
        flash('Your OTP has expired. Request a new one.', 'warning')

    if request.method == 'POST':
        otp = request.form.get('otp', '').strip()
        expected_digest = session.get('reset_otp_digest')
        expires_at = session.get('reset_expires_at')
        submitted_digest = password_reset_otp_digest(otp) if re.fullmatch(r'\d{6}', otp) else ''
        if (
            not expected_digest
            or not expires_at
            or time.time() >= expires_at
            or not hmac.compare_digest(submitted_digest, expected_digest)
        ):
            if expires_at and time.time() >= expires_at:
                session.pop('reset_otp_digest', None)
                session.pop('reset_expires_at', None)
            flash('Invalid OTP.', 'danger')
            return render_template('auth/verify_otp.html')

        session['reset_verified'] = True
        session.pop('reset_otp_digest', None)
        flash('OTP verified. Choose a new password.', 'success')
        return redirect(url_for('reset_password'))

    return render_template('auth/verify_otp.html')

@app.route('/resend-otp', methods=['POST'])
def resend_otp():
    email = session.get('reset_email')
    if not email:
        flash('Request a password reset OTP first.', 'warning')
        return redirect(url_for('forgot_password'))

    session.pop('reset_otp_digest', None)
    session.pop('reset_expires_at', None)
    session.pop('reset_verified', None)

    conn = get_db_connection()
    user = conn.execute(
        'SELECT email FROM users WHERE LOWER(email) = ?', (email.lower(),)
    ).fetchone()
    conn.close()

    if user:
        otp = f"{secrets.randbelow(900000) + 100000:06d}"
        try:
            send_password_reset_otp(email, otp)
        except Exception as error:
            print(f"Failed to resend password reset OTP to {email}: {error}", flush=True)
            app.logger.exception("Failed to resend password reset OTP to %s", email)
        else:
            session['reset_otp_digest'] = password_reset_otp_digest(otp)
            session['reset_expires_at'] = time.time() + PASSWORD_RESET_OTP_TTL

    flash('OTP sent to your email if account exists.', 'success')
    return redirect(url_for('verify_otp'))

@app.route('/reset-password', methods=['GET', 'POST'])
def reset_password():
    email = session.get('reset_email')
    expires_at = session.get('reset_expires_at')
    if (
        not email
        or not session.get('reset_verified')
        or not expires_at
        or time.time() >= expires_at
    ):
        session.pop('reset_verified', None)
        flash('Verify your OTP before resetting your password.', 'warning')
        return redirect(url_for('verify_otp') if email else url_for('forgot_password'))

    conn = get_db_connection()
    user = conn.execute(
        'SELECT id, role FROM users WHERE LOWER(email) = ?', (email.lower(),)
    ).fetchone()
    if not user:
        conn.close()
        session.pop('reset_email', None)
        session.pop('reset_otp_digest', None)
        session.pop('reset_expires_at', None)
        session.pop('reset_verified', None)
        flash('No account was found for this email. Request a new password reset.', 'danger')
        return redirect(url_for('forgot_password'))

    if request.method == 'POST':
        password = request.form.get('password', '')
        confirm_password = request.form.get('confirm_password', '')
        if len(password) < 8:
            conn.close()
            flash('Your new password must be at least 8 characters long.', 'danger')
            return render_template('auth/reset_password.html')
        if password != confirm_password:
            conn.close()
            flash('The passwords do not match.', 'danger')
            return render_template('auth/reset_password.html')

        conn.execute(
            'UPDATE users SET password_hash = ? WHERE id = ?',
            (generate_password_hash(password), user['id'])
        )
        conn.commit()
        conn.close()
        role = user['role']
        session.clear()
        flash('Your password has been reset. Please sign in with your new password.', 'success')
        return redirect(url_for('login', role=role))

    conn.close()
    return render_template('auth/reset_password.html')

@app.route('/demo/<role>')
def demo_login(role):
    demo_accounts = {
        'customer': 'customer@rentalhub.com',
        'owner': 'owner@rentalhub.com',
        'admin': 'admin@rentalhub.com',
    }
    dashboard_routes = {
        'customer': 'customer_dashboard',
        'owner': 'owner_dashboard',
        'admin': 'admin_dashboard',
    }
    if role not in demo_accounts:
        abort(404)

    conn = get_db_connection()
    user = conn.execute(
        'SELECT * FROM users WHERE email = ? AND role = ?',
        (demo_accounts[role], role)
    ).fetchone()
    conn.close()
    if not user:
        flash('Demo account is unavailable. Please try again after restarting the app.', 'warning')
        return redirect(url_for('login', role=role))

    session.clear()
    session['user_id'] = user['id']
    session['user_name'] = user['name']
    session['user_role'] = user['role']
    session['user_email'] = user['email']
    flash(f"Signed in as demo {role}.", 'success')
    return redirect(url_for(dashboard_routes[role]))

@app.route('/my-bookings')
@app.route('/my_bookings')
@login_required()
def my_bookings():
    if session.get('user_role') == 'owner':
        return redirect(url_for('owner_dashboard'))
    return customer_dashboard()

@app.route('/register/<role>', methods=['GET', 'POST'])
def register(role):
    if role not in ['customer', 'owner']:
        flash("Invalid registration role.", "danger")
        return redirect(url_for('index'))

    if request.method == 'POST':
        name = request.form.get('name', '').strip()
        email = request.form.get('email', '').strip().lower()
        phone = request.form.get('phone', '').strip()
        password = request.form.get('password', '')
        dob = request.form.get('dob', '').strip()
        dl_number = request.form.get('dl_number', '').strip().upper()
        aadhar_number = request.form.get('aadhar_number', '').strip()
        address = request.form.get('address', '').strip()
        city = request.form.get('city', '').strip()
        pincode = request.form.get('pincode', '').strip()

        form_data = request.form
        if not all((name, email, phone, password, dob, dl_number, aadhar_number, address, city, pincode)):
            flash('Please fill all required fields.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)

        if not re.fullmatch(r'[^@\s]+@[^@\s]+\.[^@\s]+', email):
            flash('Enter a valid email address.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)

        if len(password) < 8:
            flash('Password must be at least 8 characters long.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)

        try:
            birth_date = datetime.strptime(dob, '%Y-%m-%d').date()
        except ValueError:
            flash('Enter a valid date of birth.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)
        today = date.today()
        age = today.year - birth_date.year - ((today.month, today.day) < (birth_date.month, birth_date.day))
        if birth_date > today or age < 18:
            flash('You must be at least 18 years old to register.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)

        # --- PHONE NUMBER CONDITION ADDED - 10 digits starting 6-9 ---
        if not re.fullmatch(r'[6-9][0-9]{9}', phone):
            flash('Invalid phone number! Must be 10 digits starting with 6, 7, 8, or 9 only.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)
        
        # --- DL NUMBER CONDITION ADDED ---
        dl_clean = dl_number.replace("-", "").replace(" ", "").strip()

        # Condition 1: Must be exactly 15 chars
        if len(dl_clean) != 15:
            flash(f"DL Number Invalid: Must be 15 characters (You entered {len(dl_clean)}). Eg: KA0120210001234", "danger")
            return render_template('auth/register.html', role=role, form_data=form_data)

        # Condition 2: First 2 letters must be State Code, next 13 numbers
        if not re.match(r'^[A-Z]{2}[0-9]{13}$', dl_clean):
            flash("DL Format Invalid: First 2 letters (KA, DL, MH, TN) + 13 numbers. Eg: KA0120210001234", "danger")
            return render_template('auth/register.html', role=role, form_data=form_data)

        if not re.fullmatch(r'[0-9]{6}', pincode):
            flash('Pincode must be exactly 6 digits.', 'danger')
            return render_template('auth/register.html', role=role, form_data=form_data)

        for field, label in (
            ('dl_document', 'Driving License'),
            ('aadhar_document', 'Aadhar'),
        ):
            document = request.files.get(field)
            if document and document.filename and not allowed_file(document.filename):
                flash(
                    f'{label} photo must be a PNG, JPG, JPEG, WEBP, or GIF image.',
                    'danger'
                )
                return render_template('auth/register.html', role=role, form_data=form_data)

        if not re.fullmatch(r'[0-9]{12}', aadhar_number):
            flash('Aadhar Number Invalid: Must be 12 digits.', 'danger')
            return render_template('auth/register.html', role=role, form_data=request.form)

        conn = get_db_connection()
        existing = conn.execute("SELECT id FROM users WHERE LOWER(email) = ?", (email,)).fetchone()
        if existing:
            conn.close()
            flash("An account with this email already exists. Please log in.", "warning")
            return redirect(url_for('login', role=role))
        dl_file = request.files.get('dl_document')
        aadhar_file = request.files.get('aadhar_document')

        dl_doc_name = None
        aadhar_doc_name = None

        if dl_file and dl_file.filename:
            saved_dl = save_file(dl_file, Config.DOCUMENTS_FOLDER)
            if saved_dl:
                dl_doc_name = f"/static/uploads/documents/{saved_dl}"

        if aadhar_file and aadhar_file.filename:
            saved_aadhar = save_file(aadhar_file, Config.DOCUMENTS_FOLDER)
            if saved_aadhar:
                aadhar_doc_name = f"/static/uploads/documents/{saved_aadhar}"

        password_hash = generate_password_hash(password)

        cursor = conn.cursor()
        cursor.execute('''
            INSERT INTO users (
                role, name, email, phone, password_hash, dob,
                dl_number, dl_document, aadhar_number, aadhar_document,
                address, city, pincode, kyc_status, kyc_notes
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ''', (
            role, name, email, phone, password_hash, dob,
            dl_clean, dl_doc_name, aadhar_number, aadhar_doc_name,
            address, city, pincode,
            'pending', 'Submitted for verification'
        ))
        conn.commit()
        new_user_id = cursor.lastrowid
        conn.close()

        # Log user in into pending session
        session['user_id'] = new_user_id
        session['user_name'] = name
        session['user_role'] = role
        session['user_email'] = email

        flash("Registration successful! Your Driving License & Aadhar details have been submitted for Admin verification.", "success")
        return redirect(url_for('kyc_status'))

    return render_template('auth/register.html', role=role, form_data={})
    

@app.route('/kyc-status')
def kyc_status():
    if 'user_id' not in session:
        return redirect(url_for('login'))
    
    conn = get_db_connection()
    user = conn.execute("SELECT * FROM users WHERE id = ?", (session['user_id'],)).fetchone()
    conn.close()

    if not user:
        session.clear()
        return redirect(url_for('login'))

    # If already approved, redirect to proper dashboard
    if user['kyc_status'] == 'approved':
        flash("Your KYC verification is approved!", "success")
        if user['role'] == 'owner':
            return redirect(url_for('owner_dashboard'))
        elif user['role'] == 'customer':
            return redirect(url_for('customer_dashboard'))
        else:
            return redirect(url_for('admin_dashboard'))

    return render_template('auth/kyc_status.html', user=user)

@app.route('/logout')
def logout():
    session.clear()
    flash("You have been securely logged out.", "info")
    return redirect(url_for('index'))

# -------------------------------------------------------------
# Booking & Payment Checkout
# -------------------------------------------------------------
@app.route('/book/<int:vehicle_id>', methods=['POST'])
def create_booking(vehicle_id):
    if 'user_id' not in session:
        flash("Please log in to book a vehicle.", "warning")
        return redirect(url_for('login', role='customer'))

    conn = get_db_connection()
    user = conn.execute("SELECT * FROM users WHERE id = ?", (session['user_id'],)).fetchone()

    if not user:
        conn.close()
        session.clear()
        flash("Please log in to book a vehicle.", "warning")
        return redirect(url_for('login', role='customer'))

    if user['kyc_status'] != 'approved':
        conn.close()
        flash("Your account is pending Admin KYC approval. Bookings will unlock once verified.", "warning")
        return redirect(url_for('kyc_status'))

    vehicle = conn.execute("SELECT * FROM vehicles WHERE id = ?", (vehicle_id,)).fetchone()
    if not vehicle or vehicle['status'] not in ('available', 'booked'):
        conn.close()
        flash("This vehicle is currently not available for booking.", "danger")
        return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))

    pickup_date_str = request.form.get('pickup_date')
    return_date_str = request.form.get('return_date')
    pickup_time = request.form.get('pickup_time', '10:00')
    return_time = request.form.get('return_time', '10:00')

    try:
        p_date = datetime.strptime(pickup_date_str, '%Y-%m-%d').date()
        r_date = datetime.strptime(return_date_str, '%Y-%m-%d').date()
        pickup_datetime = booking_datetime(pickup_date_str, pickup_time)
        return_datetime = booking_datetime(return_date_str, return_time)
        if return_datetime <= pickup_datetime:
            raise ValueError('Return must be after pickup.')
        total_days = (r_date - p_date).days
        if total_days <= 0:
            total_days = 1
    except (TypeError, ValueError):
        conn.close()
        flash("Invalid rental dates selected.", "danger")
        return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))

    if has_booking_conflict(conn, vehicle_id, pickup_datetime, return_datetime):
        conn.close()
        flash("This vehicle is already booked for the selected dates and times. Please select another slot.", "danger")
        return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))

    daily_rate = float(vehicle['daily_rate'])
    base_amount = daily_rate * total_days
    security_deposit = float(vehicle['security_deposit'] or Config.DEFAULT_SECURITY_DEPOSIT)
    gst_amount = round((base_amount * Config.GST_PERCENT) / 100.0, 2)
    platform_fee = Config.PLATFORM_FEE
    total_amount = round(base_amount + security_deposit + gst_amount + platform_fee, 2)

    booking_code = f"VRH-BK-{datetime.now().strftime('%y%m%d')}-{uuid.uuid4().hex[:4].upper()}"

    cursor = conn.cursor()
    cursor.execute('''
        INSERT INTO bookings (
            booking_code, vehicle_id, customer_id, owner_id, pickup_date, pickup_time,
            return_date, return_time, total_days, daily_rate, base_amount, security_deposit,
            gst_amount, platform_fee, total_amount, status
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'pending_payment')
    ''', (
        booking_code, vehicle['id'], user['id'], vehicle['owner_id'],
        pickup_date_str, pickup_time, return_date_str, return_time,
        total_days, daily_rate, base_amount, security_deposit,
        gst_amount, platform_fee, total_amount
    ))
    booking_id = cursor.lastrowid
    conn.commit()
    conn.close()
    

    return redirect(url_for('checkout', booking_id=booking_id))

@app.route('/checkout/<int:booking_id>')
@login_required()
def checkout(booking_id):
    conn = get_db_connection()
    booking = conn.execute('''
        SELECT b.*, v.title as vehicle_title, v.brand as vehicle_brand, v.model as vehicle_model,
               v.category as vehicle_category, v.primary_image as vehicle_image, v.city as vehicle_city,
               u.name as owner_name, u.phone as owner_phone
        FROM bookings b
        JOIN vehicles v ON b.vehicle_id = v.id
        JOIN users u ON b.owner_id = u.id
        WHERE b.id = ? AND b.customer_id = ?
    ''', (booking_id, session['user_id'])).fetchone()

    conn.close()

    if not booking:
        flash("Booking request not found.", "danger")
        return redirect(url_for('customer_dashboard'))

    if booking['status'] == 'confirmed':
        flash("This booking is already paid and confirmed!", "info")
        return redirect(url_for('invoice', booking_id=booking['id']))

    if booking['status'] != 'pending_payment':
        flash('This booking is not available for payment.', 'warning')
        return redirect(url_for('customer_dashboard'))

    city_key = str(booking['vehicle_city'] or '').strip().lower()
    pickup_coords = CITY_COORDS.get(city_key, CITY_COORDS['bangalore'])
    pickup_city_name = city_key.title() if city_key in CITY_COORDS else 'Bangalore'
    pickup_zoom = 12 if city_key == 'jigani' else 11

    customer = get_db_connection()
    user = customer.execute(
        'SELECT name, email, phone FROM users WHERE id = ?', (session['user_id'],)
    ).fetchone()
    customer.close()
    return render_template(
        'booking/checkout.html',
        booking=booking,
        customer=user,
        pickup_lng=pickup_coords[0],
        pickup_lat=pickup_coords[1],
        pickup_city_name=pickup_city_name,
        pickup_zoom=pickup_zoom
    )

@app.route('/booking-success/<int:booking_id>')
@login_required('customer')
def booking_success(booking_id):
    conn = get_db_connection()
    booking = conn.execute('''
        SELECT b.*, v.title as vehicle_title, v.primary_image as vehicle_image,
               v.city as vehicle_city
        FROM bookings b
        JOIN vehicles v ON b.vehicle_id = v.id
        WHERE b.id = ? AND b.customer_id = ? AND b.status = 'confirmed'
    ''', (booking_id, session['user_id'])).fetchone()
    conn.close()
    if not booking:
        flash('Booking confirmation not found.', 'danger')
        return redirect(url_for('customer_dashboard'))
    return render_template('booking/success.html', booking=booking)

@app.route('/invoice/<int:booking_id>')
@login_required()
def invoice(booking_id):
    conn = get_db_connection()
    booking = conn.execute('''
        SELECT b.*, v.title as vehicle_title, v.brand as vehicle_brand, v.model as vehicle_model,
               v.category as vehicle_category, v.registration_number, v.primary_image as vehicle_image,
               v.pickup_location, v.city as vehicle_city,
               cust.name as customer_name, cust.email as customer_email, cust.phone as customer_phone,
               cust.dl_number as customer_dl, cust.aadhar_number as customer_aadhar, cust.address as customer_address,
               own.name as owner_name, own.email as owner_email, own.phone as owner_phone
        FROM bookings b
        JOIN vehicles v ON b.vehicle_id = v.id
        JOIN users cust ON b.customer_id = cust.id
        JOIN users own ON b.owner_id = own.id
        WHERE b.id = ?
    ''', (booking_id,)).fetchone()

    if not booking:
        conn.close()
        flash("Invoice not found.", "danger")
        return redirect(url_for('index'))

    # Security check: only customer, vehicle owner, or admin can see the invoice
    user_id = session.get('user_id')
    user_role = session.get('user_role')
    if user_role != 'admin' and user_id not in [booking['customer_id'], booking['owner_id']]:
        conn.close()
        flash("You do not have permission to view this invoice.", "danger")
        return redirect(url_for('index'))

    conn.close()

    if booking['status'] not in ('confirmed', 'active', 'completed'):
        flash("A confirmed booking is required before a booking slip can be viewed.", "warning")
        return redirect(url_for('checkout', booking_id=booking_id))

    return render_template('booking/invoice.html', booking=booking)

@app.route('/cancel-booking/<int:booking_id>', methods=['POST'])
@login_required()
def cancel_booking(booking_id):
    conn = get_db_connection()
    booking = conn.execute("SELECT * FROM bookings WHERE id = ?", (booking_id,)).fetchone()
    
    if not booking:
        conn.close()
        flash("Booking not found.", "danger")
        return redirect(url_for('customer_dashboard'))

    user_id = session.get('user_id')
    user_role = session.get('user_role')

    if user_role != 'admin' and user_id != booking['customer_id'] and user_id != booking['owner_id']:
        conn.close()
        flash("Unauthorized action.", "danger")
        return redirect(url_for('customer_dashboard'))
    if booking['status'] in ('return_requested', 'completed'):
        conn.close()
        flash("A return-requested or completed booking cannot be cancelled.", "warning")
        if user_role == 'owner':
            return redirect(url_for('owner_dashboard'))
        if user_role == 'admin':
            return redirect(url_for('admin_dashboard'))
        return redirect(url_for('customer_bookings'))

    cursor = conn.cursor()
    cursor.execute("UPDATE bookings SET status = 'cancelled' WHERE id = ?", (booking_id,))
    remaining_bookings = conn.execute(
        '''SELECT 1 FROM bookings
           WHERE vehicle_id = ?
             AND status IN ('pending_payment', 'confirmed', 'active', 'return_requested')
           LIMIT 1''',
        (booking['vehicle_id'],)
    ).fetchone()
    cursor.execute(
        "UPDATE vehicles SET status = ? WHERE id = ?",
        ('booked' if remaining_bookings else 'available', booking['vehicle_id'])
    )
    conn.commit()
    conn.close()

    flash("Booking has been cancelled and vehicle availability restored.", "info")
    if user_role == 'owner':
        return redirect(url_for('owner_dashboard'))
    return redirect(url_for('customer_dashboard'))

# -------------------------------------------------------------
# Customer Dashboard & Customer Vehicle Listing
# -------------------------------------------------------------
@app.route('/customer/dashboard')
@login_required('customer')
def customer_dashboard():
    customer_id = session['user_id']
    conn = get_db_connection()
    user = conn.execute("SELECT * FROM users WHERE id = ?", (customer_id,)).fetchone()
    stats = conn.execute('''
        SELECT
            COALESCE(SUM(CASE
                WHEN status IN ('confirmed', 'active', 'completed') AND payment_status = 'paid'
                THEN total_amount ELSE 0 END), 0) AS total_spent,
            SUM(CASE WHEN status IN ('confirmed', 'active', 'return_requested') THEN 1 ELSE 0 END) AS active_count,
            COUNT(*) AS total_bookings
        FROM bookings
        WHERE customer_id = ?
    ''', (customer_id,)).fetchone()
    conn.close()
    return render_template('customer/dashboard.html', user=user, stats=stats)

@app.route('/customer/bookings')
@login_required('customer')
def customer_bookings():
    conn = get_db_connection()
    bookings = conn.execute('''
        SELECT b.*, v.title as vehicle_title, v.primary_image as vehicle_image, v.city as vehicle_city,
               u.name as owner_name, u.phone as owner_phone
        FROM bookings b
        JOIN vehicles v ON b.vehicle_id = v.id
        JOIN users u ON b.owner_id = u.id
        WHERE b.customer_id = ?
        ORDER BY b.pickup_date DESC, b.id DESC
    ''', (session['user_id'],)).fetchall()
    conn.close()

    today = date.today()
    bookings = [dict(booking) for booking in bookings]
    for booking in bookings:
        end_date = parse_date(booking.get('return_date'))
        start_date=parse_date(booking.get('pickup_date'))
        is_paid = str(booking.get('payment_status') or '').lower() == 'paid'
        if booking.get('status') in ('confirmed', 'active', 'return_requested', 'completed'):
            booking['display_status'] = booking['status'].replace('_', ' ').title()
            booking['is_expired'] = False
        elif start_date and start_date < today and not is_paid:
            booking['display_status'] = 'Expired'
            booking['is_expired'] = True
        else:
            booking['display_status'] = booking.get('status', 'pending_payment')
            booking['is_expired'] = False
    return render_template('customer/bookings.html', bookings=bookings)

@app.route('/return_vehicle/<int:booking_id>', methods=['POST'])
@login_required('customer')
def return_vehicle(booking_id):
    photo = request.files.get('return_photo')
    if not photo or not photo.filename:
        flash('Upload one vehicle return photo to request the return.', 'danger')
        return redirect(url_for('customer_bookings'))
    if not allowed_file(photo.filename):
        flash('Return photo must be a PNG, JPG, JPEG, WEBP, or GIF image.', 'danger')
        return redirect(url_for('customer_bookings'))

    conn = get_db_connection()
    booking = conn.execute(
        '''SELECT id, status FROM bookings
           WHERE id = ? AND customer_id = ?''',
        (booking_id, session['user_id'])
    ).fetchone()
    if not booking:
        conn.close()
        flash('Booking not found.', 'danger')
        return redirect(url_for('customer_bookings'))
    if booking['status'] != 'confirmed':
        conn.close()
        flash('Only confirmed bookings can be returned.', 'warning')
        return redirect(url_for('customer_bookings'))

    saved_name = save_file(photo, Config.RETURNS_FOLDER)
    if not saved_name:
        conn.close()
        flash('The return photo could not be saved. Please upload it again.', 'danger')
        return redirect(url_for('customer_bookings'))

    return_photo = f'/static/uploads/returns/{saved_name}'
    return_otp = f'{secrets.randbelow(10000):04d}'
    try:
        conn.execute('BEGIN IMMEDIATE')
        cursor = conn.execute(
            '''UPDATE bookings
               SET status = 'return_requested', return_otp = ?, return_photo = ?
               WHERE id = ? AND customer_id = ? AND status = 'confirmed' ''',
            (return_otp, return_photo, booking_id, session['user_id'])
        )
        if cursor.rowcount != 1:
            conn.rollback()
            os.remove(os.path.join(Config.RETURNS_FOLDER, saved_name))
            flash('This booking is no longer eligible for return.', 'warning')
            return redirect(url_for('customer_bookings'))
        conn.commit()
    except Exception:
        conn.rollback()
        os.remove(os.path.join(Config.RETURNS_FOLDER, saved_name))
        app.logger.exception('Unable to request return for booking %s', booking_id)
        raise
    finally:
        conn.close()

    flash(
        f'Return requested. Show this OTP to Owner: {return_otp}',
        'success'
    )
    return redirect(url_for('customer_bookings'))

@app.route('/confirm_return/<int:booking_id>', methods=['POST'])
@login_required()
def confirm_return(booking_id):
    user_role = session.get('user_role')
    if user_role not in ('owner', 'admin'):
        abort(403)
    submitted_otp = request.form.get('return_otp', '').strip()
    if not re.fullmatch(r'\d{4}', submitted_otp):
        flash('Invalid OTP.', 'danger')
        return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))

    conn = get_db_connection()
    try:
        conn.execute('BEGIN IMMEDIATE')
        booking = conn.execute(
            '''SELECT id, vehicle_id, owner_id, status, return_otp, return_date,
                      total_amount
               FROM bookings WHERE id = ?''',
            (booking_id,)
        ).fetchone()
        if not booking:
            conn.rollback()
            flash('Return request not found.', 'danger')
            return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))
        if user_role == 'owner' and booking['owner_id'] != session['user_id']:
            conn.rollback()
            abort(403)
        if booking['status'] != 'return_requested' or not booking['return_otp']:
            conn.rollback()
            flash('This booking has no pending return request.', 'warning')
            return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))

        if not hmac.compare_digest(submitted_otp, booking['return_otp']):
            conn.rollback()
            flash('Invalid OTP.', 'danger')
            return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))

        end_date = parse_date(booking['return_date'])
        if not end_date:
            conn.rollback()
            app.logger.error('Invalid return date for booking %s', booking_id)
            flash('Booking return date is invalid. Please contact support.', 'danger')
            return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))
        late_days = max((date.today() - end_date).days, 0)
        late_fine = late_days * 200
        conn.execute(
            '''UPDATE bookings
               SET status = 'completed', return_otp = NULL,
                   late_fine = ?, total_amount = total_amount + ?
               WHERE id = ? AND status = 'return_requested' ''',
            (late_fine, late_fine, booking_id)
        )
        other_bookings = conn.execute(
            '''SELECT 1 FROM bookings
               WHERE vehicle_id = ? AND id != ?
                 AND status IN ('pending_payment', 'confirmed', 'active', 'return_requested')
               LIMIT 1''',
            (booking['vehicle_id'], booking_id)
        ).fetchone()
        conn.execute(
            'UPDATE vehicles SET status = ? WHERE id = ?',
            ('booked' if other_bookings else 'available', booking['vehicle_id'])
        )
        conn.commit()
    except Exception:
        conn.rollback()
        app.logger.exception('Unable to confirm return for booking %s', booking_id)
        raise
    finally:
        conn.close()

    if late_fine:
        flash(
            f'Return confirmed. Late fine: {late_days} day(s) × ₹200 = ₹{late_fine:,.2f}.',
            'success'
        )
    else:
        flash('Return confirmed. Vehicle is available again.', 'success')
    return redirect(url_for('admin_dashboard' if user_role == 'admin' else 'owner_dashboard'))

@app.route('/customer/create-razorpay-order/<int:booking_id>', methods=['POST'])
@login_required('customer')
def create_razorpay_order(booking_id):
    conn = get_db_connection()
    booking = conn.execute('''
        SELECT id, customer_id, pickup_date, return_date,payment_status, status, total_amount
        FROM bookings
        WHERE id = ?
    ''', (booking_id,)).fetchone()
    if not booking:
        conn.close()
        return jsonify({'error': 'Booking not found.'}), 404
    if booking['customer_id'] != session['user_id']:
        conn.close()
        abort(403)
    start_date = parse_date(booking['pickup_date'])
    if start_date and start_date < date.today():
        conn.close()
        return jsonify({'error': 'Booking expired - Due date over'}), 400
    if str(booking['payment_status'] or '').lower() == 'paid':
        conn.close()
        return jsonify({'error': 'This booking has already been paid.'}), 400
    if booking['status'] not in ('pending_payment', 'confirmed'):
        conn.close()
        return jsonify({'error': 'This booking is not available for payment.'}), 400
    if not razorpay_client:
        conn.close()
        app.logger.error('Razorpay is not configured; set RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET.')
        return jsonify({'error': 'Online payment is temporarily unavailable.'}), 503

    amount = round(float(booking['total_amount']) * 100)
    try:
        order = razorpay_client.order.create({
            'amount': amount,
            'currency': 'INR',
            'receipt': f"booking-{booking_id}",
            'notes': {'booking_id': str(booking_id)},
        })
    except Exception:
        conn.close()
        app.logger.exception('Unable to create Razorpay order for booking %s', booking_id)
        return jsonify({'error': 'Unable to create payment order. Please try again.'}), 502

    cursor = conn.execute(
        '''UPDATE bookings SET razorpay_order_id = ?
           WHERE id = ? AND customer_id = ? AND payment_status != 'paid'
             AND status IN ('pending_payment', 'confirmed')''',
        (order['id'], booking_id, session['user_id'])
    )
    if cursor.rowcount != 1:
        conn.close()
        return jsonify({'error': 'This booking is no longer available for payment.'}), 409
    conn.commit()
    conn.close()
    return jsonify({
        'order_id': order['id'],
        'amount': amount,
        'key_id': RAZORPAY_KEY_ID,
        'booking_id': booking_id,
    })

@app.route('/customer/verify-payment', methods=['POST'])
@login_required('customer')
def verify_razorpay_payment():
    if not razorpay_client:
        app.logger.error('Razorpay is not configured; set RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET.')
        return jsonify({'success': False, 'error': 'Online payment is temporarily unavailable.'}), 503

    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({'success': False, 'error': 'Payment verification details are missing.'}), 400
    order_id = payload.get('razorpay_order_id', '')
    payment_id = payload.get('razorpay_payment_id', '')
    signature = payload.get('razorpay_signature', '')
    if not all(isinstance(value, str) and value for value in (order_id, payment_id, signature)):
        return jsonify({'success': False, 'error': 'Payment verification details are missing.'}), 400

    pickup_lat = payload.get('pickup_lat', '')
    pickup_lng = payload.get('pickup_lng', '')
    pickup_address = payload.get('pickup_address', '')
    if not isinstance(pickup_lat, str) or not isinstance(pickup_lng, str) or not isinstance(pickup_address, str):
        return jsonify({'success': False, 'error': 'Pickup location details are invalid.'}), 400
    if pickup_lat or pickup_lng:
        try:
            latitude = float(pickup_lat)
            longitude = float(pickup_lng)
            if not (-90 <= latitude <= 90 and -180 <= longitude <= 180):
                raise ValueError('Pickup coordinates are out of range.')
        except ValueError:
            return jsonify({'success': False, 'error': 'Pickup coordinates are invalid.'}), 400
    else:
        pickup_lat = pickup_lng = ''

    conn = get_db_connection()
    booking = conn.execute('''
        SELECT id, customer_id, vehicle_id, razorpay_order_id, payment_status, status,
               pickup_date, pickup_time, return_date, return_time, total_amount
        FROM bookings
        WHERE razorpay_order_id = ? AND customer_id = ?
    ''', (order_id, session['user_id'])).fetchone()
    if not booking:
        conn.close()
        return jsonify({'success': False, 'error': 'Payment order not found for this account.'}), 404
    if str(booking['payment_status'] or '').lower() == 'paid':
        conn.close()
        return jsonify({
            'success': True,
            'message': 'Payment is already verified.',
            'redirect_url': url_for('booking_success', booking_id=booking['id']),
        })
    if booking['status'] not in ('pending_payment', 'confirmed'):
        conn.close()
        return jsonify({'success': False, 'error': 'This booking is no longer available.'}), 409

    try:
        razorpay_client.utility.verify_payment_signature({
            'razorpay_order_id': order_id,
            'razorpay_payment_id': payment_id,
            'razorpay_signature': signature,
        })
    except Exception:
        conn.close()
        app.logger.exception('Razorpay signature verification failed for booking %s', booking['id'])
        return jsonify({'success': False, 'error': 'Payment verification failed.'}), 400

    try:
        gateway_payment = razorpay_client.payment.fetch(payment_id)
    except Exception:
        conn.close()
        app.logger.exception('Unable to retrieve Razorpay payment for booking %s', booking['id'])
        return jsonify({'success': False, 'error': 'Unable to verify payment status. Please contact support.'}), 502

    expected_amount = round(float(booking['total_amount']) * 100)
    if (
        gateway_payment.get('order_id') != order_id
        or gateway_payment.get('currency') != 'INR'
        or gateway_payment.get('amount') != expected_amount
        or gateway_payment.get('status') != 'captured'
    ):
        conn.close()
        app.logger.warning('Razorpay payment details did not match booking %s', booking['id'])
        return jsonify({'success': False, 'error': 'Payment is not captured or does not match this booking.'}), 400

    try:
        conn.execute('BEGIN IMMEDIATE')
        current_booking = conn.execute(
            '''SELECT id, payment_status, status, vehicle_id, pickup_date, pickup_time,
                      return_date, return_time, total_amount
               FROM bookings
               WHERE id = ? AND customer_id = ? AND razorpay_order_id = ?''',
            (booking['id'], session['user_id'], order_id)
        ).fetchone()
        if not current_booking:
            conn.rollback()
            return jsonify({'success': False, 'error': 'Booking not found.'}), 404
        if str(current_booking['payment_status'] or '').lower() == 'paid':
            conn.commit()
            return jsonify({
                'success': True,
                'message': 'Payment is already verified.',
                'redirect_url': url_for('booking_success', booking_id=booking['id']),
            })
        if current_booking['status'] not in ('pending_payment', 'confirmed'):
            conn.rollback()
            return jsonify({'success': False, 'error': 'This booking is no longer available.'}), 409
        current_return_date = parse_date(current_booking['return_date'])
        if not current_return_date or current_return_date < date.today():
            conn.rollback()
            return jsonify({'success': False, 'error': 'This booking has expired.'}), 400
        if round(float(current_booking['total_amount']) * 100) != expected_amount:
            conn.rollback()
            return jsonify({'success': False, 'error': 'The booking amount changed. Please restart payment.'}), 409
        if has_booking_conflict(
            conn,
            current_booking['vehicle_id'],
            booking_datetime(current_booking['pickup_date'], current_booking['pickup_time']),
            booking_datetime(current_booking['return_date'], current_booking['return_time']),
            exclude_id=booking['id'],
        ):
            conn.rollback()
            return jsonify({'success': False, 'error': 'This vehicle is no longer available for those dates.'}), 409

        cursor = conn.execute('''
            UPDATE bookings
            SET status = 'confirmed', payment_status = 'paid',
                payment_method = 'Razorpay', payment_id = ?,
                pickup_lat = ?, pickup_lng = ?, pickup_address = ?
            WHERE id = ? AND customer_id = ? AND payment_status != 'paid'
        ''', (
            payment_id, pickup_lat or None, pickup_lng or None, pickup_address or None,
            booking['id'], session['user_id']
        ))
        if cursor.rowcount != 1:
            conn.rollback()
            return jsonify({'success': False, 'error': 'Booking payment could not be recorded.'}), 409
        conn.execute('''
            INSERT OR IGNORE INTO payments (
                transaction_id, booking_id, payment_method, amount, payment_status, payment_details
            ) VALUES (?, ?, 'Razorpay', ?, 'success', ?)
        ''', (
            payment_id, booking['id'], float(booking['total_amount']),
            json.dumps({'razorpay_order_id': order_id, 'razorpay_payment_id': payment_id}),
        ))
        conn.execute(
            "UPDATE vehicles SET status = 'booked' WHERE id = ?",
            (current_booking['vehicle_id'],)
        )
        conn.commit()
    except Exception:
        conn.rollback()
        app.logger.exception('Unable to save Razorpay payment for booking %s', booking['id'])
        return jsonify({'success': False, 'error': 'Unable to save payment confirmation.'}), 500
    finally:
        conn.close()

    return jsonify({
        'success': True,
        'redirect_url': url_for('booking_success', booking_id=booking['id']),
    })

@app.route('/customer/vehicles')
@login_required('customer')
def customer_vehicles():
    search = request.args.get('search', '').strip()
    query = '''
        SELECT v.*, u.name AS owner_name
        FROM vehicles v
        JOIN users u ON u.id = v.owner_id
        WHERE v.admin_approved = 1 AND v.status != 'inactive' AND v.status != 'booked'
    '''
    params = []
    if search:
        query += ''' AND (
            LOWER(v.title) LIKE LOWER(?) OR
            LOWER(v.brand) LIKE LOWER(?) OR
            LOWER(v.model) LIKE LOWER(?) OR
            LOWER(v.city) LIKE LOWER(?)
        )'''
        term = f"%{search}%"
        params.extend([term, term, term, term])
    query += " ORDER BY CASE WHEN v.status = 'available' THEN 1 ELSE 2 END, v.id DESC"

    conn = get_db_connection()
    vehicles = conn.execute(query, params).fetchall()
    conn.close()
    return render_template('customer/vehicles.html', vehicles=vehicles, search=search)

@app.route('/customer/add-vehicle', methods=['GET', 'POST'])
@login_required('customer')
def customer_add_vehicle():
    return handle_add_vehicle(user_id=session['user_id'], return_dashboard='customer_dashboard')

# -------------------------------------------------------------
# Owner Dashboard & Vehicle Management
# -------------------------------------------------------------
@app.route('/owner/dashboard')
@login_required('owner')
def owner_dashboard():
    owner_id = session['user_id']
    conn = get_db_connection()

    vehicles = conn.execute('''
        SELECT v.*,
               (SELECT COUNT(*) FROM bookings
                WHERE vehicle_id = v.id AND status IN ('confirmed', 'active', 'return_requested')
               ) as total_rentals,
               (SELECT AVG(rating) FROM reviews WHERE vehicle_id = v.id) as avg_rating
        FROM vehicles v
        WHERE v.owner_id = ?
        ORDER BY v.id DESC
    ''', (owner_id,)).fetchall()

    user = conn.execute("SELECT * FROM users WHERE id = ?", (owner_id,)).fetchone()
    gross_earnings = conn.execute('''
        SELECT COALESCE(SUM(base_amount), 0)
        FROM bookings
        WHERE owner_id = ?
          AND status IN ('confirmed', 'active', 'completed')
          AND payment_status = 'paid'
    ''', (owner_id,)).fetchone()[0]
    platform_cut = gross_earnings * 0.10  # 10% platform commission
    net_payout = gross_earnings - platform_cut
    return_requests = conn.execute('''
        SELECT b.id, b.booking_code, b.return_date, b.return_photo,
               v.title AS vehicle_title, customer.name AS customer_name
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        WHERE b.owner_id = ? AND b.status = 'return_requested'
        ORDER BY b.return_date, b.id
    ''', (owner_id,)).fetchall()

    conn.close()
    return render_template('owner/dashboard.html',
                           user=user,
                           vehicles=vehicles,
                           gross_earnings=gross_earnings,
                           platform_cut=platform_cut,
                           net_payout=net_payout,
                           return_requests=return_requests)

@app.route('/owner/fleet')
@login_required('owner')
def owner_fleet():
    conn = get_db_connection()
    vehicles = conn.execute(
        "SELECT * FROM vehicles WHERE owner_id = ? ORDER BY id DESC",
        (session['user_id'],)
    ).fetchall()
    conn.close()
    return render_template('owner/fleet.html', vehicles=vehicles)

@app.route('/owner/bookings')
@login_required('owner')
def owner_bookings():
    conn = get_db_connection()
    bookings = conn.execute('''
        SELECT b.*, v.title AS vehicle_title,
               customer.name AS customer_name,
               customer.phone AS customer_phone
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        WHERE b.vehicle_id IN (
            SELECT id FROM vehicles WHERE owner_id = ?
        )
        ORDER BY b.id DESC
    ''', (session['user_id'],)).fetchall()
    return_requests = conn.execute('''
        SELECT b.id, b.booking_code, b.return_date, b.return_photo,
               v.title AS vehicle_title, customer.name AS customer_name
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        WHERE b.owner_id = ? AND b.status = 'return_requested'
        ORDER BY b.return_date, b.id
    ''', (session['user_id'],)).fetchall()
    conn.close()
    return render_template(
        'owner/bookings.html',
        bookings=bookings,
        return_requests=return_requests
    )

@app.route('/owner/earnings')
@login_required('owner')
def owner_earnings():
    conn = get_db_connection()
    gross_earnings = conn.execute('''
        SELECT COALESCE(SUM(base_amount), 0)
        FROM bookings
        WHERE owner_id = ?
          AND status IN ('confirmed', 'active', 'completed')
          AND payment_status = 'paid'
    ''', (session['user_id'],)).fetchone()[0]
    conn.close()
    platform_cut = gross_earnings * 0.10
    net_payout = gross_earnings - platform_cut
    return render_template(
        'owner/earnings.html',
        gross_earnings=gross_earnings,
        platform_cut=platform_cut,
        net_payout=net_payout
    )

@app.route('/owner/add-vehicle', methods=['GET', 'POST'])
@login_required('owner')
def owner_add_vehicle():
    if request.method == 'GET':
        return render_template('owner/add_vehicle.html', vehicle=None)
    return handle_add_vehicle(user_id=session['user_id'], return_dashboard='owner_dashboard')

def handle_add_vehicle(user_id, return_dashboard):
    if request.method == 'POST':
        title = request.form.get('title', '').strip()
        brand = request.form.get('brand', '').strip()
        model = request.form.get('model', '').strip()
        year = request.form.get('year', 2024)
        category = request.form.get('category', 'SUV')
        transmission = request.form.get('transmission', 'Manual')
        fuel_type = request.form.get('fuel_type', 'Petrol')
        seating_capacity = request.form.get('seating_capacity', 5)
        daily_rate = request.form.get('daily_rate', 2000)
        security_deposit = request.form.get('security_deposit', 2000)
        registration_number = request.form.get('registration_number', '').strip().upper()
        city = request.form.get('city', '').strip()
        pickup_location = request.form.get('pickup_location', '').strip()
        description = request.form.get('description', '').strip()
        features = request.form.get('features', '').strip()

        # Handle images
        primary_photo_file = request.files.get('primary_photo')
        gallery_files = request.files.getlist('gallery_photos')
        photo_url_input = request.form.get('photo_url', '').strip()

        primary_image_path = None
        if primary_photo_file and primary_photo_file.filename:
            saved_name = save_file(primary_photo_file, Config.VEHICLES_FOLDER)
            if saved_name:
                primary_image_path = f"/static/uploads/vehicles/{saved_name}"

        # If no file uploaded, check if user provided a photo URL
        if not primary_image_path and photo_url_input:
            primary_image_path = photo_url_input
        elif not primary_image_path:
            # Fallback high quality default based on category
            category_defaults = {
                'SUV': 'https://images.unsplash.com/photo-1533473359331-0135ef1b58bf?auto=format&fit=crop&w=1000&q=80',
                'Sedan': 'https://images.unsplash.com/photo-1549399542-7e3f8b79c341?auto=format&fit=crop&w=1000&q=80',
                'Luxury': 'https://images.unsplash.com/photo-1555215695-3004980ad54e?auto=format&fit=crop&w=1000&q=80',
                'Bike': 'https://images.unsplash.com/photo-1558981806-ec527fa84c39?auto=format&fit=crop&w=1000&q=80',
                'EV': 'https://images.unsplash.com/photo-1563720223185-11003d516935?auto=format&fit=crop&w=1000&q=80',
            }
            primary_image_path = category_defaults.get(category, 'https://images.unsplash.com/photo-1533473359331-0135ef1b58bf?auto=format&fit=crop&w=1000&q=80')

        # Additional gallery images
        gallery_list = [primary_image_path]
        for gf in gallery_files:
            if gf and gf.filename:
                g_saved = save_file(gf, Config.VEHICLES_FOLDER)
                if g_saved:
                    gallery_list.append(f"/static/uploads/vehicles/{g_saved}")

        conn = get_db_connection()
        conn.execute('''
            INSERT INTO vehicles (
                owner_id, title, brand, model, year, category, transmission, fuel_type,
                seating_capacity, daily_rate, security_deposit, registration_number, city,
                pickup_location, description, features, primary_image, gallery_images, status, admin_approved
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'available', 1)
        ''', (
            user_id, title, brand, model, year, category, transmission, fuel_type,
            seating_capacity, daily_rate, security_deposit, registration_number, city,
            pickup_location, description, features, primary_image_path, json.dumps(gallery_list)
        ))
        conn.commit()
        conn.close()

        flash(f"Vehicle '{title}' listed successfully!", "success")
        return redirect(url_for(return_dashboard))

    return render_template('vehicles/form.html', vehicle=None, return_dashboard=return_dashboard)

@app.route('/vehicles/edit/<int:vehicle_id>', methods=['GET', 'POST'])
@login_required()
def edit_vehicle(vehicle_id):
    conn = get_db_connection()
    vehicle = conn.execute("SELECT * FROM vehicles WHERE id = ?", (vehicle_id,)).fetchone()

    if not vehicle:
        conn.close()
        flash("Vehicle not found.", "danger")
        return redirect(url_for('index'))

    # Security check: only the owner or admin can edit
    user_id = session.get('user_id')
    user_role = session.get('user_role')
    if user_role != 'admin' and user_id != vehicle['owner_id']:
        conn.close()
        flash("Unauthorized to edit this vehicle.", "danger")
        return redirect(url_for('index'))

    if request.method == 'POST':
        title = request.form.get('title', '').strip()
        brand = request.form.get('brand', '').strip()
        model = request.form.get('model', '').strip()
        year = request.form.get('year', vehicle['year'])
        category = request.form.get('category', vehicle['category'])
        transmission = request.form.get('transmission', vehicle['transmission'])
        fuel_type = request.form.get('fuel_type', vehicle['fuel_type'])
        seating_capacity = request.form.get('seating_capacity', vehicle['seating_capacity'])
        daily_rate = request.form.get('daily_rate', vehicle['daily_rate'])
        security_deposit = request.form.get('security_deposit', vehicle['security_deposit'])
        city = request.form.get('city', vehicle['city'])
        pickup_location = request.form.get('pickup_location', vehicle['pickup_location'])
        description = request.form.get('description', vehicle['description'])
        features = request.form.get('features', vehicle['features'])
        status = request.form.get('status', vehicle['status'])

        primary_image = vehicle['primary_image']
        primary_photo_file = request.files.get('primary_photo')
        photo_url_input = request.form.get('photo_url', '').strip()

        if primary_photo_file and primary_photo_file.filename:
            saved_name = save_file(primary_photo_file, Config.VEHICLES_FOLDER)
            if saved_name:
                primary_image = f"/static/uploads/vehicles/{saved_name}"
        elif photo_url_input:
            primary_image = photo_url_input

        conn.execute('''
            UPDATE vehicles SET
                title = ?, brand = ?, model = ?, year = ?, category = ?,
                transmission = ?, fuel_type = ?, seating_capacity = ?, daily_rate = ?,
                security_deposit = ?, city = ?, pickup_location = ?, description = ?,
                features = ?, status = ?, primary_image = ?
            WHERE id = ?
        ''', (
            title, brand, model, year, category, transmission, fuel_type, seating_capacity,
            daily_rate, security_deposit, city, pickup_location, description, features,
            status, primary_image, vehicle_id
        ))
        conn.commit()
        conn.close()

        flash("Vehicle details updated successfully!", "success")
        if user_role == 'owner':
            return redirect(url_for('owner_dashboard'))
        elif user_role == 'customer':
            return redirect(url_for('customer_dashboard'))
        else:
            return redirect(url_for('admin_dashboard'))

    conn.close()
    return render_template('vehicles/form.html', vehicle=vehicle)

@app.route('/vehicles/toggle-status/<int:vehicle_id>', methods=['POST'])
@login_required()
def toggle_vehicle_status(vehicle_id):
    conn = get_db_connection()
    vehicle = conn.execute("SELECT * FROM vehicles WHERE id = ?", (vehicle_id,)).fetchone()
    
    if not vehicle:
        conn.close()
        flash("Vehicle not found.", "danger")
        return redirect(url_for('index'))

    user_id = session.get('user_id')
    user_role = session.get('user_role')
    if user_role != 'admin' and user_id != vehicle['owner_id']:
        conn.close()
        flash("Unauthorized action.", "danger")
        return redirect(url_for('index'))

    new_status = 'maintenance' if vehicle['status'] == 'available' else 'available'
    conn.execute("UPDATE vehicles SET status = ? WHERE id = ?", (new_status, vehicle_id))
    conn.commit()
    conn.close()

    flash(f"Vehicle status updated to '{new_status.capitalize()}'.", "info")
    if user_role == 'owner':
        return redirect(url_for('owner_dashboard'))
    return redirect(url_for('customer_dashboard'))

# -------------------------------------------------------------
# Admin Dashboard & KYC Approval Engine
# -------------------------------------------------------------
@app.route('/admin/dashboard')
@login_required('admin')
def admin_dashboard():
    conn = get_db_connection()
    stats = {
        'total_users': conn.execute("SELECT COUNT(*) FROM users").fetchone()[0],
        'total_vehicles': conn.execute("SELECT COUNT(*) FROM vehicles").fetchone()[0],
        'pending_approvals': conn.execute(
            "SELECT COUNT(*) FROM vehicles WHERE admin_approved = 0"
        ).fetchone()[0],
        'total_revenue': conn.execute(
            "SELECT COALESCE(SUM(total_amount), 0) FROM bookings WHERE payment_status = 'paid'"
        ).fetchone()[0],
    }
    return_requests = conn.execute('''
        SELECT b.id, b.booking_code, b.return_date, b.return_photo,
               v.title AS vehicle_title, customer.name AS customer_name,
               owner.name AS owner_name
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        JOIN users owner ON owner.id = b.owner_id
        WHERE b.status = 'return_requested'
        ORDER BY b.return_date, b.id
    ''').fetchall()
    conn.close()
    return render_template(
        'admin/dashboard.html',
        stats=stats,
        return_requests=return_requests
    )

@app.route('/admin/fleet-moderation')
@login_required('admin')
def admin_fleet_moderation():
    conn = get_db_connection()
    pending_vehicles = conn.execute('''
        SELECT v.*, u.name AS owner_name, u.email AS owner_email, u.role AS owner_role
        FROM vehicles v
        JOIN users u ON u.id = v.owner_id
        WHERE v.admin_approved = 0
        ORDER BY v.id DESC
    ''').fetchall()
    conn.close()
    return render_template('admin/fleet_moderation.html', vehicles=pending_vehicles)

@app.route('/admin/users')
@login_required('admin')
def admin_users():
    conn = get_db_connection()
    users = conn.execute('''
        SELECT id, role, name, email, phone, city, kyc_status, created_at
        FROM users
        WHERE role != 'admin'
        ORDER BY id DESC
    ''').fetchall()
    conn.close()
    return render_template('admin/users.html', users=users)

@app.route('/admin/users/<int:user_id>/review')
@login_required('admin')
def admin_user_review(user_id):
    conn = get_db_connection()
    user = conn.execute(
        "SELECT * FROM users WHERE id = ? AND role != 'admin'",
        (user_id,)
    ).fetchone()
    conn.close()
    if not user:
        flash('User not found.', 'danger')
        return redirect(url_for('admin_users'))
    return render_template('admin/user_review.html', user=user)

@app.route('/admin/users/<int:user_id>/approve', methods=['POST'])
@login_required('admin')
def admin_approve_user(user_id):
    conn = get_db_connection()
    user = conn.execute(
        "SELECT id, name FROM users WHERE id = ? AND role != 'admin'",
        (user_id,)
    ).fetchone()
    if not user:
        conn.close()
        flash('User not found.', 'danger')
        return redirect(url_for('admin_users'))

    conn.execute(
        "UPDATE users SET kyc_status = 'approved', kyc_notes = ? WHERE id = ?",
        ('Identity and Driving Credentials Verified by Admin.', user_id)
    )
    conn.commit()
    conn.close()
    flash(f"User {user['name']} has been approved.", 'success')
    return redirect(url_for('admin_users'))

@app.route('/admin/users/<int:user_id>/reject', methods=['POST'])
@login_required('admin')
def admin_reject_user(user_id):
    reason = request.form.get('reason', '').strip()[:500]
    if not reason:
        reason = 'KYC documents rejected. Please check DL/Aadhar clarity.'

    conn = get_db_connection()
    user = conn.execute(
        "SELECT id, name FROM users WHERE id = ? AND role != 'admin'",
        (user_id,)
    ).fetchone()
    if not user:
        conn.close()
        flash('User not found.', 'danger')
        return redirect(url_for('admin_users'))

    conn.execute(
        "UPDATE users SET kyc_status = 'rejected', kyc_notes = ? WHERE id = ?",
        (reason, user_id)
    )
    conn.commit()
    conn.close()
    flash(f"User {user['name']} has been rejected.", 'warning')
    return redirect(url_for('admin_users'))

@app.route('/admin/bookings')
@login_required('admin')
def admin_bookings():
    conn = get_db_connection()
    bookings = conn.execute('''
        SELECT b.*, v.title AS vehicle_title,
               customer.name AS customer_name,
               customer.email AS customer_email,
               owner.name AS owner_name
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        JOIN users owner ON owner.id = b.owner_id
        ORDER BY b.id DESC
    ''').fetchall()
    return_requests = conn.execute('''
        SELECT b.id, b.booking_code, b.return_date, b.return_photo,
               v.title AS vehicle_title, customer.name AS customer_name,
               owner.name AS owner_name
        FROM bookings b
        JOIN vehicles v ON v.id = b.vehicle_id
        JOIN users customer ON customer.id = b.customer_id
        JOIN users owner ON owner.id = b.owner_id
        WHERE b.status = 'return_requested'
        ORDER BY b.return_date, b.id
    ''').fetchall()
    conn.close()
    return render_template(
        'admin/bookings.html',
        bookings=bookings,
        return_requests=return_requests
    )

@app.route('/admin/kyc/action/<int:user_id>', methods=['POST'])
@login_required('admin')
def admin_kyc_action(user_id):
    action = request.form.get('action')  # 'approve' or 'reject'
    notes = request.form.get('notes', '').strip()

    conn = get_db_connection()
    user = conn.execute("SELECT * FROM users WHERE id = ?", (user_id,)).fetchone()
    
    if not user:
        conn.close()
        flash("User not found.", "danger")
        return redirect(url_for('admin_dashboard'))

    if action == 'approve':
        status = 'approved'
        notes = notes or "Identity and Driving Credentials Verified by Admin."
        flash(f"User {user['name']} has been APPROVED! They can now log in, book, and list vehicles.", "success")
    else:
        status = 'rejected'
        notes = notes or "KYC documents rejected. Please check DL/Aadhar clarity."
        flash(f"User {user['name']} has been REJECTED. Remarks logged: {notes}", "warning")

    conn.execute("UPDATE users SET kyc_status = ?, kyc_notes = ? WHERE id = ?", (status, notes, user_id))
    conn.commit()
    conn.close()

    return redirect(url_for('admin_dashboard'))

@app.route('/admin/vehicle/toggle-approval/<int:vehicle_id>', methods=['POST'])
@login_required('admin')
def admin_toggle_vehicle(vehicle_id):
    conn = get_db_connection()
    vehicle = conn.execute("SELECT admin_approved FROM vehicles WHERE id = ?", (vehicle_id,)).fetchone()
    if vehicle:
        new_val = 0 if vehicle['admin_approved'] == 1 else 1
        conn.execute("UPDATE vehicles SET admin_approved = ? WHERE id = ?", (new_val, vehicle_id))
        conn.commit()
        flash("Vehicle visibility updated.", "info")
    conn.close()
    return redirect(url_for('admin_fleet_moderation'))

# -------------------------------------------------------------
# Reviews
# -------------------------------------------------------------
@app.route('/review/<int:vehicle_id>', methods=['POST'])
@login_required('customer')
def add_review(vehicle_id):
    try:
        rating = int(request.form.get('rating', 5))
    except (TypeError, ValueError):
        flash('Choose a rating from 1 to 5.', 'danger')
        return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))
    if not 1 <= rating <= 5:
        flash('Choose a rating from 1 to 5.', 'danger')
        return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))

    comment = request.form.get('comment', '').strip()
    customer_id = session['user_id']
    conn = get_db_connection()
    vehicle = conn.execute('SELECT id FROM vehicles WHERE id = ?', (vehicle_id,)).fetchone()
    if not vehicle:
        conn.close()
        flash('Vehicle not found.', 'danger')
        return redirect(url_for('vehicles_list'))
    conn.execute('INSERT INTO reviews (vehicle_id, customer_id, rating, comment) VALUES (?, ?, ?, ?)', (vehicle_id, customer_id, rating, comment))
    conn.commit()
    conn.close()

    flash("Thank you! Your review has been published.", "success")
    return redirect(url_for('vehicle_detail', vehicle_id=vehicle_id))

# Initialize seed data for local/dev runs and WSGI-driven app startup.
init_db()
seed_demo_users()
seed_vehicles()

if __name__ == '__main__':
    app.run(
        host='127.0.0.1',
        port=5000,
        debug=os.environ.get('FLASK_DEBUG', '').lower() == 'true'
    )