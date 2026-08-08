# -*- coding: utf-8 -*-
"""
FinancePlus - Dashboard Note, Anagrafiche, Call, Report, Calendario e Cerca Azienda
Autore: D'Angelo dr Danilo

App Streamlit locale per:
- Gestione note, collaboratori, gestori, aziende
- Video call e appuntamenti
- Report PDF per azienda
- Calendario mensile/settimanale
- Cerca Azienda su email IMAP: Vedi Tutto / Scarica Tutto / Scarica selezionati
- Archiviazione email e allegati in: archivio / MITTENTE / AZIENDA / file

NOTA SICUREZZA:
Non inserire chiavi API o password direttamente nel codice.
Usare password app Gmail/IMAP o variabili ambiente.
"""

from __future__ import annotations

import base64
import hashlib
import html
import imaplib
import io
import os
import re
import shutil
import sqlite3
import textwrap
from dataclasses import dataclass, asdict
from datetime import datetime, date, timedelta
from email import policy
from email.header import decode_header, make_header
from email.message import EmailMessage, Message
from email.parser import BytesParser
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Tuple

import streamlit as st

try:
    import pandas as pd
except Exception:  # pragma: no cover
    pd = None

try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

try:
    from reportlab.lib import colors
    from reportlab.lib.enums import TA_CENTER, TA_LEFT
    from reportlab.lib.pagesizes import A4, landscape
    from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
    from reportlab.lib.units import cm
    from reportlab.platypus import (
        BaseDocTemplate,
        Frame,
        PageTemplate,
        Paragraph,
        Spacer,
        Table,
        TableStyle,
        PageBreak,
        KeepTogether,
    )
    REPORTLAB_AVAILABLE = True
except Exception:  # pragma: no cover
    REPORTLAB_AVAILABLE = False

try:
    import fitz  # PyMuPDF
    PYMUPDF_AVAILABLE = True
except Exception:  # pragma: no cover
    PYMUPDF_AVAILABLE = False

try:
    from PyPDF2 import PdfReader
    PYPDF2_AVAILABLE = True
except Exception:  # pragma: no cover
    PYPDF2_AVAILABLE = False

try:
    from dotenv import load_dotenv
    load_dotenv()
except Exception:
    pass

# -----------------------------------------------------------------------------
# Configurazione generale
# -----------------------------------------------------------------------------

APP_TITLE = "FinancePlus - Dashboard Operativa"
APP_VERSION = "1.0"
DEFAULT_DB = "financeplus_dashboard.db"
DEFAULT_ARCHIVE = "financeplus_archivio"
TZ_NAME = "Europe/Rome"

STRUMENTI = ["CHIRO", "FACTORING", "INVOICE", "MUTUO", "PRESTITO", "CROWD"]
STATI_NOTA = ["EVASA", "INEVASA", "IN ATTESA"]
TIPI_VIDEO_CALL = ["PRATICA", "AGGIORNAMENTO"]
MESI_IT = {
    1: "GENNAIO", 2: "FEBBRAIO", 3: "MARZO", 4: "APRILE",
    5: "MAGGIO", 6: "GIUGNO", 7: "LUGLIO", 8: "AGOSTO",
    9: "SETTEMBRE", 10: "OTTOBRE", 11: "NOVEMBRE", 12: "DICEMBRE",
}

# -----------------------------------------------------------------------------
# Utility
# -----------------------------------------------------------------------------

def now_rome() -> datetime:
    if ZoneInfo:
        return datetime.now(ZoneInfo(TZ_NAME))
    return datetime.now()


def today_str() -> str:
    return now_rome().strftime("%d/%m/%Y")


def current_time_str() -> str:
    return now_rome().strftime("%H:%M")


def italian_date_suffix(dt: Optional[datetime] = None) -> str:
    dt = dt or now_rome()
    return f"{dt.day:02d}_{MESI_IT[dt.month]}_{dt.year}"


def parse_email_date(value: str | None) -> datetime:
    if not value:
        return now_rome()
    try:
        parsed = parsedate_to_datetime(value)
        if parsed.tzinfo is None and ZoneInfo:
            parsed = parsed.replace(tzinfo=ZoneInfo(TZ_NAME))
        if ZoneInfo:
            return parsed.astimezone(ZoneInfo(TZ_NAME))
        return parsed
    except Exception:
        return now_rome()


def safe_text(value: Any) -> str:
    if value is None:
        return ""
    return str(value).strip()


def sanitize_filename(name: str, max_len: int = 140) -> str:
    name = safe_text(name)
    name = re.sub(r"[\\/:*?\"<>|]+", "_", name)
    name = re.sub(r"\s+", "_", name)
    name = re.sub(r"_+", "_", name).strip("._ ")
    if not name:
        name = "SENZA_NOME"
    return name[:max_len]


def clean_display_name(name: str) -> str:
    name = safe_text(name)
    name = re.sub(r"<.*?>", "", name).strip()
    return name or "MITTENTE_SCONOSCIUTO"


def decode_mime_header(value: str | None) -> str:
    if not value:
        return ""
    try:
        return str(make_header(decode_header(value)))
    except Exception:
        return value


def unique_path(path: Path) -> Path:
    if not path.exists():
        return path
    stem = path.stem
    suffix = path.suffix
    parent = path.parent
    i = 2
    while True:
        candidate = parent / f"{stem}_{i}{suffix}"
        if not candidate.exists():
            return candidate
        i += 1


def file_hash_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def normalize_search_text(value: str) -> str:
    value = safe_text(value).lower()
    replacements = {
        "s.r.l.": "srl", "s.r.l": "srl", "srl": "srl",
        "s.p.a.": "spa", "s.p.a": "spa", "spa": "spa",
        "societa": "societa", "società": "societa",
        "&": " e ", ".": " ", ",": " ", "-": " ", "_": " ", "/": " ", "'": " ",
    }
    for old, new in replacements.items():
        value = value.replace(old, new)
    value = re.sub(r"\s+", " ", value).strip()
    return value


def company_aliases(company_name: str) -> List[str]:
    base = normalize_search_text(company_name)
    tokens = [t for t in base.split() if len(t) > 1]
    aliases = {base}
    legal_forms = {"srl", "spa", "sas", "snc", "societa", "cooperativa", "scarl", "srls"}
    aliases.add(" ".join([t for t in tokens if t not in legal_forms]))
    aliases.add(base.replace(" ", ""))
    return [a for a in aliases if a]


def contains_company(text: str, company_name: str) -> bool:
    norm = normalize_search_text(text)
    for alias in company_aliases(company_name):
        if alias and alias in norm:
            return True
    return False


def money_to_float(value: str) -> float:
    value = safe_text(value)
    value = value.replace(".", "").replace(",", ".")
    try:
        return float(value)
    except Exception:
        return 0.0


def short_text(value: str, limit: int = 450) -> str:
    value = re.sub(r"\s+", " ", safe_text(value)).strip()
    if len(value) <= limit:
        return value
    return value[: limit - 3] + "..."

# -----------------------------------------------------------------------------
# Database
# -----------------------------------------------------------------------------

@st.cache_resource(show_spinner=False)
def get_connection(db_path: str) -> sqlite3.Connection:
    conn = sqlite3.connect(db_path, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    return conn


def init_db(conn: sqlite3.Connection) -> None:
    cur = conn.cursor()
    cur.execute("""
        CREATE TABLE IF NOT EXISTS collaboratori (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            nome TEXT NOT NULL,
            cognome TEXT NOT NULL,
            mail TEXT,
            cell TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS gestori (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            nome TEXT NOT NULL,
            cognome TEXT NOT NULL,
            mail TEXT,
            cell TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS aziende (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ragione_sociale TEXT NOT NULL UNIQUE,
            partita_iva TEXT,
            amministratore TEXT,
            collaboratore_id INTEGER,
            fonte_documento TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP,
            FOREIGN KEY(collaboratore_id) REFERENCES collaboratori(id)
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS note (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            data TEXT,
            ora TEXT,
            mittente_tipo TEXT,
            mittente_id INTEGER,
            destinatario_tipo TEXT,
            destinatario_id INTEGER,
            azienda TEXT,
            banca TEXT,
            importo REAL,
            strumento TEXT,
            richiesta TEXT,
            stato TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS videocall (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            tipo TEXT,
            data TEXT,
            ora TEXT,
            organizzatore_tipo TEXT,
            organizzatore_id INTEGER,
            destinatario_tipo TEXT,
            destinatario_id INTEGER,
            azienda TEXT,
            banca TEXT,
            importo REAL,
            strumento TEXT,
            richiesta TEXT,
            oggetto TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS appuntamenti (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            data TEXT,
            ora TEXT,
            organizzatore_tipo TEXT,
            organizzatore_id INTEGER,
            destinatario_tipo TEXT,
            destinatario_id INTEGER,
            luogo TEXT,
            azienda TEXT,
            banca TEXT,
            importo REAL,
            strumento TEXT,
            richiesta TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    cur.execute("""
        CREATE TABLE IF NOT EXISTS email_archiviate (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            azienda TEXT,
            mittente TEXT,
            oggetto TEXT,
            data_mail TEXT,
            cartella TEXT,
            mail_pdf TEXT,
            allegati_json TEXT,
            hash_mail TEXT,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    """)
    conn.commit()


def execute(conn: sqlite3.Connection, query: str, params: tuple = ()) -> int:
    cur = conn.cursor()
    cur.execute(query, params)
    conn.commit()
    return int(cur.lastrowid or 0)


def fetch_all(conn: sqlite3.Connection, query: str, params: tuple = ()) -> List[sqlite3.Row]:
    cur = conn.cursor()
    cur.execute(query, params)
    return cur.fetchall()


def rows_to_df(rows: List[sqlite3.Row]):
    data = [dict(r) for r in rows]
    if pd is None:
        return data
    return pd.DataFrame(data)


def person_label(row: sqlite3.Row) -> str:
    return f"{row['nome']} {row['cognome']}".strip()


def get_people(conn: sqlite3.Connection, tipo: str) -> List[sqlite3.Row]:
    table = "collaboratori" if tipo == "Collaboratore" else "gestori"
    return fetch_all(conn, f"SELECT * FROM {table} ORDER BY cognome, nome")


def get_person_options(conn: sqlite3.Connection, tipo: str) -> Dict[str, int]:
    rows = get_people(conn, tipo)
    return {person_label(r): r["id"] for r in rows}


def get_company_names(conn: sqlite3.Connection) -> List[str]:
    rows = fetch_all(conn, "SELECT ragione_sociale FROM aziende ORDER BY ragione_sociale")
    return [r["ragione_sociale"] for r in rows]

# -----------------------------------------------------------------------------
# Estrazione PDF visura/report
# -----------------------------------------------------------------------------

def extract_pdf_text(uploaded_file) -> str:
    raw = uploaded_file.read()
    uploaded_file.seek(0)
    if PYMUPDF_AVAILABLE:
        try:
            text_parts = []
            doc = fitz.open(stream=raw, filetype="pdf")
            for page in doc:
                text_parts.append(page.get_text())
            return "\n".join(text_parts)
        except Exception:
            pass
    if PYPDF2_AVAILABLE:
        try:
            reader = PdfReader(io.BytesIO(raw))
            return "\n".join(page.extract_text() or "" for page in reader.pages)
        except Exception:
            pass
    return ""


def parse_company_from_pdf_text(text: str) -> Dict[str, str]:
    clean = re.sub(r"\s+", " ", text or " ").strip()
    partita_iva = ""
    amministratore = ""
    ragione_sociale = ""

    piva_patterns = [
        r"partita\s*iva\s*[:\-]?\s*([0-9]{11})",
        r"p\.?\s*iva\s*[:\-]?\s*([0-9]{11})",
        r"codice\s*fiscale\s*[:\-]?\s*([0-9]{11})",
    ]
    for pat in piva_patterns:
        m = re.search(pat, clean, re.I)
        if m:
            partita_iva = m.group(1)
            break

    admin_patterns = [
        r"amministratore\s+(?:unico|delegato)?\s*[:\-]?\s*([A-ZÀ-Ù' ]{5,80})",
        r"legale\s+rappresentante\s*[:\-]?\s*([A-ZÀ-Ù' ]{5,80})",
        r"titolare\s*[:\-]?\s*([A-ZÀ-Ù' ]{5,80})",
    ]
    for pat in admin_patterns:
        m = re.search(pat, clean, re.I)
        if m:
            amministratore = m.group(1).strip(" -:;,. ")
            break

    company_patterns = [
        r"denominazione\s*[:\-]?\s*([A-Z0-9À-Ù'&\.\- ]{4,100})",
        r"ragione\s+sociale\s*[:\-]?\s*([A-Z0-9À-Ù'&\.\- ]{4,100})",
        r"impresa\s*[:\-]?\s*([A-Z0-9À-Ù'&\.\- ]{4,100})",
    ]
    for pat in company_patterns:
        m = re.search(pat, clean, re.I)
        if m:
            ragione_sociale = m.group(1).strip(" -:;,. ")
            break

    if not ragione_sociale:
        # Fallback: prima riga plausibile contenente forma giuridica
        for line in (text or "").splitlines():
            candidate = line.strip()
            if re.search(r"\b(S\.R\.L\.|SRL|S\.P\.A\.|SPA|SAS|SNC)\b", candidate, re.I) and len(candidate) <= 100:
                ragione_sociale = candidate
                break

    return {
        "ragione_sociale": ragione_sociale,
        "partita_iva": partita_iva,
        "amministratore": amministratore,
    }

# -----------------------------------------------------------------------------
# PDF report e stampa email
# -----------------------------------------------------------------------------

def _pdf_styles():
    styles = getSampleStyleSheet()
    styles.add(ParagraphStyle(
        name="FPTitle",
        parent=styles["Title"],
        fontName="Helvetica-Bold",
        fontSize=20,
        leading=24,
        alignment=TA_CENTER,
        textColor=colors.HexColor("#17365D"),
        spaceAfter=16,
    ))
    styles.add(ParagraphStyle(
        name="FPHeading",
        parent=styles["Heading2"],
        fontName="Helvetica-Bold",
        fontSize=13,
        leading=16,
        textColor=colors.HexColor("#17365D"),
        spaceBefore=10,
        spaceAfter=6,
    ))
    styles.add(ParagraphStyle(
        name="FPBody",
        parent=styles["BodyText"],
        fontName="Helvetica",
        fontSize=9,
        leading=12,
        alignment=TA_LEFT,
    ))
    styles.add(ParagraphStyle(
        name="FPSmall",
        parent=styles["BodyText"],
        fontName="Helvetica",
        fontSize=8,
        leading=10,
    ))
    return styles


def _header_footer(canvas, doc):
    canvas.saveState()
    w, h = A4
    canvas.setFillColor(colors.HexColor("#17365D"))
    canvas.rect(0, h - 1.1 * cm, w, 1.1 * cm, fill=1, stroke=0)
    canvas.setFillColor(colors.white)
    canvas.setFont("Helvetica-Bold", 9)
    canvas.drawString(1.3 * cm, h - 0.7 * cm, "FinancePlus - Dashboard Operativa")
    canvas.setFillColor(colors.HexColor("#B87333"))
    canvas.setFont("Helvetica", 8)
    canvas.drawRightString(w - 1.3 * cm, 0.8 * cm, f"Pagina {doc.page}")
    canvas.restoreState()


def create_pdf_document(path: Path, title: str, elements: List[Any]) -> Path:
    if not REPORTLAB_AVAILABLE:
        raise RuntimeError("reportlab non installato. Installa: pip install reportlab")
    path.parent.mkdir(parents=True, exist_ok=True)
    doc = BaseDocTemplate(str(path), pagesize=A4, rightMargin=1.3 * cm, leftMargin=1.3 * cm, topMargin=1.8 * cm, bottomMargin=1.4 * cm)
    frame = Frame(doc.leftMargin, doc.bottomMargin, doc.width, doc.height, id="normal")
    doc.addPageTemplates([PageTemplate(id="fp", frames=[frame], onPage=_header_footer)])
    styles = _pdf_styles()
    story = [Paragraph(html.escape(title), styles["FPTitle"])] + elements
    doc.build(story)
    return path


def table_from_rows(headers: List[str], rows: List[List[Any]], max_col_width: int = 42) -> Table:
    styles = _pdf_styles()
    data = [[Paragraph(html.escape(str(h)), styles["FPSmall"]) for h in headers]]
    for row in rows:
        data.append([Paragraph(html.escape(short_text(str(cell), max_col_width)), styles["FPSmall"]) for cell in row])
    table = Table(data, repeatRows=1)
    table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#17365D")),
        ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
        ("GRID", (0, 0), (-1, -1), 0.25, colors.HexColor("#CCCCCC")),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, colors.HexColor("#F7F9FB")]),
    ]))
    return table


def generate_email_pdf(mail: "ParsedMail", target_folder: Path, suffix: str) -> Path:
    styles = _pdf_styles()
    elements: List[Any] = []
    elements.append(Paragraph("Stampa PDF della mail", styles["FPHeading"]))
    rows = [
        ["Mittente", mail.sender],
        ["Data ricezione", mail.received_dt.strftime("%d/%m/%Y %H:%M")],
        ["Oggetto", mail.subject],
        ["Allegati", ", ".join([a.filename for a in mail.attachments]) or "Nessun allegato"],
    ]
    elements.append(table_from_rows(["Campo", "Valore"], rows, max_col_width=80))
    elements.append(Spacer(1, 8))
    elements.append(Paragraph("Contenuto", styles["FPHeading"]))
    body = mail.body_text or "Nessun contenuto testuale disponibile."
    for block in textwrap.wrap(body, width=1100, break_long_words=False, replace_whitespace=False):
        elements.append(Paragraph(html.escape(block).replace("\n", "<br/>"), styles["FPBody"]))
        elements.append(Spacer(1, 4))
    name = unique_path(target_folder / f"MAIL_{suffix}.pdf")
    create_pdf_document(name, f"Mail - {mail.subject or suffix}", elements)
    return name


def generate_simple_listing_pdf(title: str, rows: List[sqlite3.Row], output_path: Path) -> Path:
    styles = _pdf_styles()
    elements: List[Any] = []
    if rows:
        # Unione delle colonne: utile quando il PDF contiene tabelle diverse
        # come collaboratori/gestori/aziende oppure videocall/appuntamenti.
        headers: List[str] = []
        for r in rows:
            for key in r.keys():
                if key not in headers:
                    headers.append(key)
        table_rows = []
        for r in rows:
            available = set(r.keys())
            table_rows.append([r[h] if h in available else "" for h in headers])
        elements.append(table_from_rows(headers, table_rows, max_col_width=50))
    else:
        elements.append(Paragraph("Nessun dato disponibile.", styles["FPBody"]))
    return create_pdf_document(output_path, title, elements)


def generate_company_report(conn: sqlite3.Connection, azienda: str, output_folder: Path) -> Path:
    styles = _pdf_styles()
    output_folder.mkdir(parents=True, exist_ok=True)
    elements: List[Any] = []

    azienda_rows = fetch_all(conn, "SELECT * FROM aziende WHERE ragione_sociale = ?", (azienda,))
    note_rows = fetch_all(conn, "SELECT * FROM note WHERE azienda = ? ORDER BY data DESC, ora DESC", (azienda,))
    vc_rows = fetch_all(conn, "SELECT * FROM videocall WHERE azienda = ? ORDER BY data DESC, ora DESC", (azienda,))
    app_rows = fetch_all(conn, "SELECT * FROM appuntamenti WHERE azienda = ? ORDER BY data DESC, ora DESC", (azienda,))
    mail_rows = fetch_all(conn, "SELECT * FROM email_archiviate WHERE azienda = ? ORDER BY data_mail DESC", (azienda,))

    elements.append(Paragraph("Anagrafica azienda", styles["FPHeading"]))
    if azienda_rows:
        headers = ["Ragione sociale", "P.IVA", "Amministratore", "Collaboratore ID"]
        rows = [[r["ragione_sociale"], r["partita_iva"], r["amministratore"], r["collaboratore_id"]] for r in azienda_rows]
        elements.append(table_from_rows(headers, rows, max_col_width=60))
    else:
        elements.append(Paragraph("Azienda non presente in anagrafica: report generato sui dati disponibili.", styles["FPBody"]))

    elements.append(Paragraph("Note per stato", styles["FPHeading"]))
    status_counts = {s: 0 for s in STATI_NOTA}
    for r in note_rows:
        status_counts[r["stato"]] = status_counts.get(r["stato"], 0) + 1
    elements.append(table_from_rows(["Stato", "Numero"], [[k, v] for k, v in status_counts.items()]))

    if note_rows:
        elements.append(Paragraph("Dettaglio note", styles["FPHeading"]))
        elements.append(table_from_rows(["Data", "Ora", "Banca", "Importo", "Strumento", "Stato", "Richiesta"],
            [[r["data"], r["ora"], r["banca"], r["importo"], r["strumento"], r["stato"], r["richiesta"]] for r in note_rows], max_col_width=55))

    if vc_rows:
        elements.append(Paragraph("Video call", styles["FPHeading"]))
        elements.append(table_from_rows(["Tipo", "Data", "Ora", "Banca", "Importo", "Strumento", "Richiesta/Oggetto"],
            [[r["tipo"], r["data"], r["ora"], r["banca"], r["importo"], r["strumento"], r["richiesta"] or r["oggetto"]] for r in vc_rows], max_col_width=55))

    if app_rows:
        elements.append(Paragraph("Appuntamenti", styles["FPHeading"]))
        elements.append(table_from_rows(["Data", "Ora", "Luogo", "Banca", "Importo", "Strumento", "Richiesta"],
            [[r["data"], r["ora"], r["luogo"], r["banca"], r["importo"], r["strumento"], r["richiesta"]] for r in app_rows], max_col_width=55))

    if mail_rows:
        elements.append(Paragraph("Email archiviate", styles["FPHeading"]))
        elements.append(table_from_rows(["Data", "Mittente", "Oggetto", "Cartella"],
            [[r["data_mail"], r["mittente"], r["oggetto"], r["cartella"]] for r in mail_rows], max_col_width=60))

    out = unique_path(output_folder / f"REPORT_{sanitize_filename(azienda)}_{italian_date_suffix()}.pdf")
    return create_pdf_document(out, f"Report azienda - {azienda}", elements)

# -----------------------------------------------------------------------------
# Email parsing, ricerca e archiviazione
# -----------------------------------------------------------------------------

@dataclass
class AttachmentData:
    filename: str
    content_type: str
    payload: bytes
    size: int

@dataclass
class ParsedMail:
    uid: str
    sender: str
    sender_email: str
    subject: str
    date_header: str
    received_dt: datetime
    body_text: str
    attachments: List[AttachmentData]
    raw_hash: str


def extract_email_address(sender: str) -> str:
    m = re.search(r"<([^>]+)>", sender or "")
    if m:
        return m.group(1).strip()
    if "@" in (sender or ""):
        return sender.strip()
    return ""


def extract_sender_name(sender: str) -> str:
    sender = decode_mime_header(sender or "")
    name = re.sub(r"<[^>]+>", "", sender).strip().strip('"')
    if not name:
        email_addr = extract_email_address(sender)
        name = email_addr.split("@")[0] if email_addr else "MITTENTE_SCONOSCIUTO"
    return clean_display_name(name)


def message_body_text(msg: Message) -> str:
    parts: List[str] = []
    if msg.is_multipart():
        for part in msg.walk():
            ctype = part.get_content_type()
            disp = str(part.get_content_disposition() or "")
            if disp == "attachment":
                continue
            if ctype == "text/plain":
                try:
                    content = part.get_content()
                except Exception:
                    payload = part.get_payload(decode=True) or b""
                    charset = part.get_content_charset() or "utf-8"
                    content = payload.decode(charset, errors="replace")
                parts.append(content)
            elif ctype == "text/html" and not parts:
                try:
                    content = part.get_content()
                except Exception:
                    payload = part.get_payload(decode=True) or b""
                    charset = part.get_content_charset() or "utf-8"
                    content = payload.decode(charset, errors="replace")
                content = re.sub(r"<br\s*/?>", "\n", content, flags=re.I)
                content = re.sub(r"</p>", "\n", content, flags=re.I)
                content = re.sub(r"<.*?>", " ", content)
                parts.append(html.unescape(content))
    else:
        try:
            content = msg.get_content()
        except Exception:
            payload = msg.get_payload(decode=True) or b""
            charset = msg.get_content_charset() or "utf-8"
            content = payload.decode(charset, errors="replace")
        if msg.get_content_type() == "text/html":
            content = re.sub(r"<.*?>", " ", content)
            content = html.unescape(content)
        parts.append(content)
    text = "\n".join(parts)
    text = re.sub(r"\r", "", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def message_attachments(msg: Message) -> List[AttachmentData]:
    attachments: List[AttachmentData] = []
    for part in msg.walk():
        filename = part.get_filename()
        disposition = part.get_content_disposition()
        if not filename and disposition != "attachment":
            continue
        payload = part.get_payload(decode=True)
        if not payload:
            continue
        decoded_name = decode_mime_header(filename or "ALLEGATO")
        attachments.append(AttachmentData(
            filename=sanitize_filename(decoded_name),
            content_type=part.get_content_type(),
            payload=payload,
            size=len(payload),
        ))
    return attachments


def parse_raw_email(uid: str, raw: bytes) -> ParsedMail:
    msg = BytesParser(policy=policy.default).parsebytes(raw)
    subject = decode_mime_header(msg.get("Subject", ""))
    sender_header = decode_mime_header(msg.get("From", ""))
    date_header = decode_mime_header(msg.get("Date", ""))
    received_dt = parse_email_date(date_header)
    body = message_body_text(msg)
    attachments = message_attachments(msg)
    return ParsedMail(
        uid=uid,
        sender=extract_sender_name(sender_header),
        sender_email=extract_email_address(sender_header),
        subject=subject,
        date_header=date_header,
        received_dt=received_dt,
        body_text=body,
        attachments=attachments,
        raw_hash=file_hash_bytes(raw),
    )


def connect_imap(host: str, port: int, username: str, password: str, ssl: bool = True):
    if ssl:
        client = imaplib.IMAP4_SSL(host, port)
    else:
        client = imaplib.IMAP4(host, port)
    client.login(username, password)
    return client


def fetch_recent_emails(client, mailbox: str = "INBOX", limit: int = 150) -> List[ParsedMail]:
    status, _ = client.select(mailbox, readonly=True)
    if status != "OK":
        raise RuntimeError(f"Impossibile aprire la cartella IMAP: {mailbox}")
    status, data = client.search(None, "ALL")
    if status != "OK":
        raise RuntimeError("Ricerca IMAP non riuscita")
    ids = data[0].split()
    ids = ids[-limit:]
    parsed: List[ParsedMail] = []
    for msg_id in reversed(ids):
        status, msg_data = client.fetch(msg_id, "(RFC822)")
        if status != "OK" or not msg_data:
            continue
        raw = None
        for part in msg_data:
            if isinstance(part, tuple):
                raw = part[1]
                break
        if not raw:
            continue
        parsed.append(parse_raw_email(msg_id.decode("ascii", errors="ignore"), raw))
    return parsed


def relevance_score(mail: ParsedMail, company: str) -> Tuple[int, List[str]]:
    score = 0
    reasons: List[str] = []
    if contains_company(mail.subject, company):
        score += 70
        reasons.append("azienda trovata nell'oggetto")
    if contains_company(mail.body_text, company):
        score += 40
        reasons.append("azienda trovata nel contenuto")
    attachment_names = " ".join(a.filename for a in mail.attachments)
    if contains_company(attachment_names, company):
        score += 35
        reasons.append("azienda trovata nel nome allegati")
    if contains_company(mail.sender, company) or contains_company(mail.sender_email, company):
        score += 15
        reasons.append("azienda trovata nel mittente")
    return score, reasons


def intelligent_summary(mail: ParsedMail, company: str, use_ai: bool = False) -> str:
    base = f"Oggetto: {mail.subject}\nMittente: {mail.sender}\nData: {mail.received_dt.strftime('%d/%m/%Y %H:%M')}\n"
    body = short_text(mail.body_text, 1600)
    attachment_list = ", ".join(a.filename for a in mail.attachments) or "nessun allegato"

    if use_ai and os.getenv("OPENAI_API_KEY"):
        try:
            from openai import OpenAI
            client = OpenAI()
            prompt = (
                "Sintetizza in italiano questa email per un archivio aziendale. "
                "Indica: azienda citata, oggetto operativo, documenti allegati, azioni richieste, urgenze. "
                "Rispondi in massimo 8 righe.\n\n"
                f"Azienda cercata: {company}\n{base}\nAllegati: {attachment_list}\nCorpo:\n{body}"
            )
            resp = client.chat.completions.create(
                model=os.getenv("OPENAI_MODEL", "gpt-4o-mini"),
                messages=[{"role": "user", "content": prompt}],
                temperature=0.2,
            )
            return resp.choices[0].message.content.strip()
        except Exception as exc:
            return f"Sintesi automatica base, IA non disponibile: {exc}\n\n{basic_summary(mail, attachment_list)}"

    return basic_summary(mail, attachment_list)


def basic_summary(mail: ParsedMail, attachment_list: str) -> str:
    body_preview = short_text(mail.body_text, 650)
    return (
        f"Email ricevuta da {mail.sender} il {mail.received_dt.strftime('%d/%m/%Y alle %H:%M')}. "
        f"Oggetto: {mail.subject or 'senza oggetto'}. "
        f"Allegati: {attachment_list}. "
        f"Contenuto sintetico: {body_preview or 'nessun testo leggibile.'}"
    )


def search_company_emails(
    host: str,
    port: int,
    username: str,
    password: str,
    mailbox: str,
    company: str,
    limit: int,
    use_ssl: bool = True,
) -> List[Tuple[ParsedMail, int, List[str]]]:
    client = connect_imap(host, port, username, password, ssl=use_ssl)
    try:
        mails = fetch_recent_emails(client, mailbox=mailbox, limit=limit)
    finally:
        try:
            client.logout()
        except Exception:
            pass
    results: List[Tuple[ParsedMail, int, List[str]]] = []
    for mail in mails:
        score, reasons = relevance_score(mail, company)
        if score > 0:
            results.append((mail, score, reasons))
    results.sort(key=lambda item: (item[1], item[0].received_dt), reverse=True)
    return results


def target_company_folder(base_archive: Path, mittente: str, azienda: str) -> Path:
    folder = base_archive / sanitize_filename(mittente) / sanitize_filename(azienda)
    folder.mkdir(parents=True, exist_ok=True)
    return folder


def save_attachment(att: AttachmentData, target_folder: Path, suffix: str) -> Path:
    original = sanitize_filename(att.filename)
    stem = Path(original).stem or "ALLEGATO"
    ext = Path(original).suffix or ""
    new_name = f"{stem}_{suffix}{ext}"
    out = unique_path(target_folder / new_name)
    out.write_bytes(att.payload)
    return out


def archive_mail_and_attachments(
    conn: sqlite3.Connection,
    mail: ParsedMail,
    azienda: str,
    archive_root: Path,
) -> Dict[str, Any]:
    suffix = italian_date_suffix(mail.received_dt)
    folder = target_company_folder(archive_root, mail.sender, azienda)
    saved_attachments: List[str] = []
    for att in mail.attachments:
        saved = save_attachment(att, folder, suffix)
        saved_attachments.append(str(saved))
    mail_pdf = generate_email_pdf(mail, folder, suffix)
    execute(conn, """
        INSERT INTO email_archiviate
        (azienda, mittente, oggetto, data_mail, cartella, mail_pdf, allegati_json, hash_mail)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
    """, (
        azienda,
        mail.sender,
        mail.subject,
        mail.received_dt.isoformat(),
        str(folder),
        str(mail_pdf),
        "\n".join(saved_attachments),
        mail.raw_hash,
    ))
    return {"folder": folder, "mail_pdf": mail_pdf, "attachments": saved_attachments}

# -----------------------------------------------------------------------------
# UI helpers
# -----------------------------------------------------------------------------

def setup_page():
    st.set_page_config(page_title=APP_TITLE, page_icon="📘", layout="wide")
    st.markdown("""
    <style>
    .main .block-container {padding-top: 1.2rem;}
    .fp-card {background:#ffffff;border:1px solid #e8eef4;border-radius:14px;padding:18px;margin-bottom:12px;box-shadow:0 1px 4px rgba(0,0,0,.04);}
    .fp-title {color:#17365D;font-weight:800;}
    .fp-sub {color:#B87333;font-weight:700;}
    .stButton>button {border-radius:10px;font-weight:700;}
    </style>
    """, unsafe_allow_html=True)


def sidebar_config() -> Tuple[str, Path, sqlite3.Connection]:
    st.sidebar.title("FinancePlus")
    st.sidebar.caption(f"Versione {APP_VERSION}")
    db_path = st.sidebar.text_input("Database SQLite", value=DEFAULT_DB)
    archive_root = Path(st.sidebar.text_input("Cartella archivio", value=DEFAULT_ARCHIVE))
    conn = get_connection(db_path)
    init_db(conn)
    return db_path, archive_root, conn


def show_metric_cards(conn: sqlite3.Connection):
    cols = st.columns(5)
    counts = [
        ("Collaboratori", fetch_all(conn, "SELECT COUNT(*) c FROM collaboratori")[0]["c"]),
        ("Gestori", fetch_all(conn, "SELECT COUNT(*) c FROM gestori")[0]["c"]),
        ("Aziende", fetch_all(conn, "SELECT COUNT(*) c FROM aziende")[0]["c"]),
        ("Note", fetch_all(conn, "SELECT COUNT(*) c FROM note")[0]["c"]),
        ("Email archiviate", fetch_all(conn, "SELECT COUNT(*) c FROM email_archiviate")[0]["c"]),
    ]
    for col, (label, value) in zip(cols, counts):
        col.metric(label, value)


def select_person(conn: sqlite3.Connection, label: str, prefix: str) -> Tuple[str, Optional[int]]:
    tipo = st.selectbox(f"{label} - categoria", ["Collaboratore", "Gestore"], key=f"{prefix}_tipo")
    options = get_person_options(conn, tipo)
    if not options:
        st.warning(f"Nessun {tipo.lower()} salvato. Inseriscilo prima in Anagrafica.")
        return tipo, None
    selected = st.selectbox(f"{label} - seleziona", list(options.keys()), key=f"{prefix}_id")
    return tipo, options[selected]


def show_pdf_download(path: Path, label: str = "Scarica PDF"):
    if path.exists():
        st.success(f"PDF generato: {path}")
        st.download_button(label, data=path.read_bytes(), file_name=path.name, mime="application/pdf")

# -----------------------------------------------------------------------------
# Moduli Streamlit
# -----------------------------------------------------------------------------

def page_dashboard(conn: sqlite3.Connection):
    st.title("📘 Dashboard FinancePlus")
    st.write("Gestione centralizzata di note, anagrafiche, call, appuntamenti, report, calendario e archivio email aziendali.")
    show_metric_cards(conn)

    st.subheader("Stato note")
    rows = fetch_all(conn, "SELECT stato, COUNT(*) totale FROM note GROUP BY stato")
    if rows and pd is not None:
        st.dataframe(rows_to_df(rows), use_container_width=True, hide_index=True)
    elif rows:
        st.json([dict(r) for r in rows])
    else:
        st.info("Nessuna nota inserita.")

    st.subheader("Ultime email archiviate")
    rows = fetch_all(conn, "SELECT azienda, mittente, oggetto, data_mail, cartella FROM email_archiviate ORDER BY created_at DESC LIMIT 10")
    if rows and pd is not None:
        st.dataframe(rows_to_df(rows), use_container_width=True, hide_index=True)
    elif rows:
        st.json([dict(r) for r in rows])
    else:
        st.info("Nessuna email archiviata.")


def page_note(conn: sqlite3.Connection):
    st.title("📝 Nota")
    tab_new, tab_list = st.tabs(["Nuova Nota", "Elenco Note"])

    with tab_new:
        st.subheader("Nuova Nota")
        col1, col2 = st.columns(2)
        data = col1.text_input("Data", value=today_str())
        ora = col2.text_input("Ora", value=current_time_str())
        mittente_tipo, mittente_id = select_person(conn, "Mittente", "nota_mitt")
        destinatario_tipo, destinatario_id = select_person(conn, "Destinatario", "nota_dest")
        col3, col4, col5 = st.columns(3)
        azienda = col3.text_input("Azienda")
        banca = col4.text_input("Banca")
        importo = col5.text_input("Importo")
        strumento = st.selectbox("Strumento", STRUMENTI)
        richiesta = st.text_area("Richiesta", height=160)
        stato = st.selectbox("Stato", STATI_NOTA)
        if st.button("Salva Nota", type="primary"):
            execute(conn, """
                INSERT INTO note
                (data, ora, mittente_tipo, mittente_id, destinatario_tipo, destinatario_id, azienda, banca, importo, strumento, richiesta, stato)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """, (data, ora, mittente_tipo, mittente_id, destinatario_tipo, destinatario_id, azienda, banca, money_to_float(importo), strumento, richiesta, stato))
            st.success("Nota salvata correttamente.")

    with tab_list:
        st.subheader("Elenco Note")
        filtro = st.selectbox("Filtro stato", ["TUTTE"] + STATI_NOTA)
        if filtro == "TUTTE":
            rows = fetch_all(conn, "SELECT * FROM note ORDER BY data DESC, ora DESC")
        else:
            rows = fetch_all(conn, "SELECT * FROM note WHERE stato = ? ORDER BY data DESC, ora DESC", (filtro,))
        if rows and pd is not None:
            st.dataframe(rows_to_df(rows), use_container_width=True, hide_index=True)
        elif rows:
            st.json([dict(r) for r in rows])
        else:
            st.info("Nessuna nota trovata.")
        if st.button("Genera PDF Note"):
            path = generate_simple_listing_pdf("Elenco Note", rows, Path("report") / f"ELENCO_NOTE_{italian_date_suffix()}.pdf")
            show_pdf_download(path)


def page_anagrafica(conn: sqlite3.Connection):
    st.title("👥 Anagrafica")
    tab_collab, tab_gestore, tab_azienda, tab_elenco = st.tabs([
        "Inserisci Collaboratore", "Inserisci Gestore", "Inserisci Azienda", "Elenchi"
    ])

    with tab_collab:
        st.subheader("Inserisci Collaboratore")
        with st.form("form_collab"):
            nome = st.text_input("Nome")
            cognome = st.text_input("Cognome")
            mail = st.text_input("Mail")
            cell = st.text_input("Cell")
            submitted = st.form_submit_button("Salva Collaboratore")
        if submitted:
            execute(conn, "INSERT INTO collaboratori (nome, cognome, mail, cell) VALUES (?, ?, ?, ?)", (nome, cognome, mail, cell))
            st.success("Collaboratore salvato.")

    with tab_gestore:
        st.subheader("Inserisci Gestore")
        with st.form("form_gestore"):
            nome = st.text_input("Nome", key="gest_nome")
            cognome = st.text_input("Cognome", key="gest_cognome")
            mail = st.text_input("Mail", key="gest_mail")
            cell = st.text_input("Cell", key="gest_cell")
            submitted = st.form_submit_button("Salva Gestore")
        if submitted:
            execute(conn, "INSERT INTO gestori (nome, cognome, mail, cell) VALUES (?, ?, ?, ?)", (nome, cognome, mail, cell))
            st.success("Gestore salvato.")

    with tab_azienda:
        st.subheader("Inserisci Azienda")
        uploaded = st.file_uploader("Inserisci Visura / Report PDF", type=["pdf"])
        extracted = {"ragione_sociale": "", "partita_iva": "", "amministratore": ""}
        if uploaded:
            with st.spinner("Lettura PDF in corso..."):
                text = extract_pdf_text(uploaded)
                extracted = parse_company_from_pdf_text(text)
            st.info("Dati estratti automaticamente. Puoi correggerli prima del salvataggio.")
        collab_options = get_person_options(conn, "Collaboratore")
        with st.form("form_azienda"):
            ragione = st.text_input("Ragione sociale", value=extracted.get("ragione_sociale", ""))
            piva = st.text_input("P.IVA", value=extracted.get("partita_iva", ""))
            amministratore = st.text_input("Nome Cognome Amministratore", value=extracted.get("amministratore", ""))
            if collab_options:
                collab_label = st.selectbox("Collaboratore", list(collab_options.keys()))
                collab_id = collab_options[collab_label]
            else:
                st.warning("Prima di collegare l'azienda, inserisci almeno un collaboratore.")
                collab_id = None
            submitted = st.form_submit_button("Salva Azienda")
        if submitted:
            try:
                execute(conn, """
                    INSERT INTO aziende (ragione_sociale, partita_iva, amministratore, collaboratore_id, fonte_documento)
                    VALUES (?, ?, ?, ?, ?)
                """, (ragione, piva, amministratore, collab_id, uploaded.name if uploaded else "manuale"))
                st.success("Azienda salvata.")
            except sqlite3.IntegrityError:
                st.error("Azienda già presente. Usa una ragione sociale diversa oppure aggiorna manualmente il database.")

    with tab_elenco:
        st.subheader("Elenco Gestori, Collaboratori e Aziende")
        for title, table in [("Collaboratori", "collaboratori"), ("Gestori", "gestori"), ("Aziende", "aziende")]:
            st.markdown(f"### {title}")
            rows = fetch_all(conn, f"SELECT * FROM {table} ORDER BY id DESC")
            if rows and pd is not None:
                st.dataframe(rows_to_df(rows), use_container_width=True, hide_index=True)
            elif rows:
                st.json([dict(r) for r in rows])
            else:
                st.info(f"Nessun dato in {title}.")
        if st.button("Genera PDF Anagrafiche"):
            rows = []
            for table in ["collaboratori", "gestori", "aziende"]:
                rows.extend(fetch_all(conn, f"SELECT '{table}' AS sezione, * FROM {table}"))
            path = generate_simple_listing_pdf("Elenco Gestori, Collaboratori e Aziende", rows, Path("report") / f"ELENCO_ANAGRAFICHE_{italian_date_suffix()}.pdf")
            show_pdf_download(path)


def page_call(conn: sqlite3.Connection):
    st.title("🎥 Call / Video Call / Appuntamenti")
    tab_vcall, tab_app, tab_list = st.tabs(["Nuova Video Call", "Nuovo Appuntamento", "Elenco"])

    with tab_vcall:
        tipo = st.selectbox("Tipo Video Call", TIPI_VIDEO_CALL)
        col1, col2 = st.columns(2)
        data = col1.text_input("Data", value=today_str(), key="vc_data")
        ora = col2.text_input("Ora", value=current_time_str(), key="vc_ora")
        org_tipo, org_id = select_person(conn, "Organizzatore", "vc_org")
        if tipo == "PRATICA":
            dest_tipo, dest_id = select_person(conn, "Destinatario", "vc_dest")
            aziende = get_company_names(conn)
            azienda = st.selectbox("Azienda", aziende) if aziende else st.text_input("Azienda")
            col3, col4, col5 = st.columns(3)
            banca = col3.text_input("Banca", key="vc_banca")
            importo = col4.text_input("Importo", key="vc_importo")
            strumento = col5.selectbox("Strumento", STRUMENTI, key="vc_strumento")
            richiesta = st.text_area("Richiesta", height=150, key="vc_richiesta")
            oggetto = ""
        else:
            dest_tipo, dest_id = "", None
            azienda = ""
            banca = ""
            importo = "0"
            strumento = ""
            richiesta = ""
            oggetto = st.text_area("Oggetto", height=150, key="vc_oggetto")
        if st.button("Salva Video Call", type="primary"):
            execute(conn, """
                INSERT INTO videocall
                (tipo, data, ora, organizzatore_tipo, organizzatore_id, destinatario_tipo, destinatario_id, azienda, banca, importo, strumento, richiesta, oggetto)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """, (tipo, data, ora, org_tipo, org_id, dest_tipo, dest_id, azienda, banca, money_to_float(importo), strumento, richiesta, oggetto))
            st.success("Video Call salvata.")

    with tab_app:
        col1, col2 = st.columns(2)
        data = col1.text_input("Data", value=today_str(), key="app_data")
        ora = col2.text_input("Ora", value=current_time_str(), key="app_ora")
        org_tipo, org_id = select_person(conn, "Organizzatore", "app_org")
        dest_tipo, dest_id = select_person(conn, "Destinatario", "app_dest")
        luogo = st.text_input("Luogo")
        aziende = get_company_names(conn)
        azienda = st.selectbox("Azienda", aziende, key="app_az") if aziende else st.text_input("Azienda", key="app_az_manual")
        col3, col4, col5 = st.columns(3)
        banca = col3.text_input("Banca", key="app_banca")
        importo = col4.text_input("Importo", key="app_importo")
        strumento = col5.selectbox("Strumento", STRUMENTI, key="app_strumento")
        richiesta = st.text_area("Richiesta", height=150, key="app_richiesta")
        if st.button("Salva Appuntamento", type="primary"):
            execute(conn, """
                INSERT INTO appuntamenti
                (data, ora, organizzatore_tipo, organizzatore_id, destinatario_tipo, destinatario_id, luogo, azienda, banca, importo, strumento, richiesta)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """, (data, ora, org_tipo, org_id, dest_tipo, dest_id, luogo, azienda, banca, money_to_float(importo), strumento, richiesta))
            st.success("Appuntamento salvato.")

    with tab_list:
        st.subheader("Elenco Video Call")
        vc_rows = fetch_all(conn, "SELECT * FROM videocall ORDER BY data DESC, ora DESC")
        if vc_rows and pd is not None:
            st.dataframe(rows_to_df(vc_rows), use_container_width=True, hide_index=True)
        else:
            st.info("Nessuna video call." if not vc_rows else str([dict(r) for r in vc_rows]))
        st.subheader("Elenco Appuntamenti")
        app_rows = fetch_all(conn, "SELECT * FROM appuntamenti ORDER BY data DESC, ora DESC")
        if app_rows and pd is not None:
            st.dataframe(rows_to_df(app_rows), use_container_width=True, hide_index=True)
        else:
            st.info("Nessun appuntamento." if not app_rows else str([dict(r) for r in app_rows]))
        if st.button("Genera PDF Video Call e Appuntamenti"):
            rows = []
            rows.extend(fetch_all(conn, "SELECT 'VIDEO_CALL' AS sezione, * FROM videocall"))
            rows.extend(fetch_all(conn, "SELECT 'APPUNTAMENTO' AS sezione, * FROM appuntamenti"))
            path = generate_simple_listing_pdf("Elenco Video Call e Appuntamenti", rows, Path("report") / f"ELENCO_CALL_APP_{italian_date_suffix()}.pdf")
            show_pdf_download(path)


def page_report(conn: sqlite3.Connection):
    st.title("📊 Report")
    aziende = get_company_names(conn)
    if not aziende:
        st.warning("Inserisci almeno un'azienda prima di generare un report.")
        return
    azienda = st.selectbox("Seleziona Azienda", aziende)
    if st.button("Genera Report Azienda", type="primary"):
        path = generate_company_report(conn, azienda, Path("report"))
        show_pdf_download(path, "Scarica Report PDF")

    st.subheader("Anteprima dati collegati")
    for title, query in [
        ("Note", "SELECT * FROM note WHERE azienda = ?"),
        ("Video Call", "SELECT * FROM videocall WHERE azienda = ?"),
        ("Appuntamenti", "SELECT * FROM appuntamenti WHERE azienda = ?"),
        ("Email archiviate", "SELECT * FROM email_archiviate WHERE azienda = ?"),
    ]:
        rows = fetch_all(conn, query, (azienda,))
        st.markdown(f"### {title}")
        if rows and pd is not None:
            st.dataframe(rows_to_df(rows), use_container_width=True, hide_index=True)
        elif rows:
            st.json([dict(r) for r in rows])
        else:
            st.info("Nessun dato.")


def parse_date_ddmmyyyy(value: str) -> Optional[date]:
    try:
        return datetime.strptime(value, "%d/%m/%Y").date()
    except Exception:
        return None


def page_calendar(conn: sqlite3.Connection):
    st.title("🗓️ Calendario")
    mode = st.radio("Vista", ["Mensile", "Settimanale"], horizontal=True)
    ref = st.date_input("Data di riferimento", value=now_rome().date())

    events: List[Dict[str, Any]] = []
    for r in fetch_all(conn, "SELECT 'NOTA' tipo, data, ora, azienda, richiesta, stato FROM note"):
        d = parse_date_ddmmyyyy(r["data"])
        if d:
            events.append({"data": d, "ora": r["ora"], "tipo": r["tipo"], "azienda": r["azienda"], "descrizione": r["richiesta"], "stato": r["stato"]})
    for r in fetch_all(conn, "SELECT 'VIDEO CALL' tipo, data, ora, azienda, COALESCE(richiesta, oggetto) descrizione, '' stato FROM videocall"):
        d = parse_date_ddmmyyyy(r["data"])
        if d:
            events.append({"data": d, "ora": r["ora"], "tipo": r["tipo"], "azienda": r["azienda"], "descrizione": r["descrizione"], "stato": ""})
    for r in fetch_all(conn, "SELECT 'APPUNTAMENTO' tipo, data, ora, azienda, richiesta descrizione, luogo stato FROM appuntamenti"):
        d = parse_date_ddmmyyyy(r["data"])
        if d:
            events.append({"data": d, "ora": r["ora"], "tipo": r["tipo"], "azienda": r["azienda"], "descrizione": r["descrizione"], "stato": r["stato"]})

    if mode == "Mensile":
        filtered = [e for e in events if e["data"].year == ref.year and e["data"].month == ref.month]
    else:
        start = ref - timedelta(days=ref.weekday())
        end = start + timedelta(days=6)
        filtered = [e for e in events if start <= e["data"] <= end]
        st.caption(f"Settimana: {start.strftime('%d/%m/%Y')} - {end.strftime('%d/%m/%Y')}")

    filtered.sort(key=lambda e: (e["data"], e["ora"]))
    if filtered and pd is not None:
        df = pd.DataFrame(filtered)
        df["data"] = df["data"].apply(lambda d: d.strftime("%d/%m/%Y"))
        st.dataframe(df, use_container_width=True, hide_index=True)
    elif filtered:
        st.json(filtered)
    else:
        st.info("Nessun evento nel periodo selezionato.")


def page_cerca_azienda(conn: sqlite3.Connection, archive_root: Path):
    st.title("🔎 Cerca Azienda nelle email")
    st.write(
        "Cerca il nome azienda in oggetto, contenuto della mail, mittente e nomi degli allegati. "
        "Puoi usare **Vedi Tutto**, **Scarica Tutto** oppure selezionare una o più email e scaricarle nella cartella cliente."
    )

    with st.expander("Configurazione email IMAP", expanded=True):
        col1, col2, col3 = st.columns([2, 1, 1])
        host = col1.text_input("Host IMAP", value=os.getenv("IMAP_HOST", "imap.gmail.com"))
        port = col2.number_input("Porta", value=int(os.getenv("IMAP_PORT", "993")), min_value=1, max_value=9999)
        mailbox = col3.text_input("Cartella", value=os.getenv("IMAP_MAILBOX", "INBOX"))
        username = st.text_input("Email / Username", value=os.getenv("IMAP_USERNAME", ""))
        password = st.text_input("Password app / password IMAP", value=os.getenv("IMAP_PASSWORD", ""), type="password")
        col4, col5 = st.columns(2)
        limit = col4.slider("Numero massimo email recenti da analizzare", min_value=20, max_value=1000, value=150, step=10)
        use_ai = col5.checkbox("Sintesi con IA se OPENAI_API_KEY è configurata", value=False)

    aziende = get_company_names(conn)
    st.subheader("Azienda da cercare")
    col_a, col_b = st.columns([2, 1])
    azienda_manual = col_a.text_input("Nome azienda", placeholder="Esempio: BelGarden")
    azienda_saved = col_b.selectbox("Oppure scegli azienda salvata", [""] + aziende)
    azienda = azienda_saved or azienda_manual

    col_btn1, col_btn2 = st.columns(2)
    vedi = col_btn1.button("VEDI TUTTO", type="primary", use_container_width=True)
    scarica_tutto = col_btn2.button("SCARICA TUTTO", use_container_width=True)

    if (vedi or scarica_tutto) and not azienda:
        st.error("Scrivi o seleziona il nome azienda.")
        return
    if (vedi or scarica_tutto) and (not username or not password):
        st.error("Inserisci credenziali IMAP. Per Gmail serve una password per app.")
        return

    if vedi or scarica_tutto:
        with st.spinner("Analisi email in corso: oggetto, testo, mittente e allegati..."):
            try:
                results = search_company_emails(host, int(port), username, password, mailbox, azienda, int(limit))
            except Exception as exc:
                st.error(f"Errore ricerca email: {exc}")
                return
        st.session_state["email_results"] = results
        st.session_state["email_company"] = azienda
        st.success(f"Trovate {len(results)} email pertinenti a '{azienda}'.")

    results = st.session_state.get("email_results", [])
    current_company = st.session_state.get("email_company", azienda)

    if scarica_tutto and results:
        if not REPORTLAB_AVAILABLE:
            st.error("Per creare i PDF delle email devi installare reportlab: pip install reportlab")
            return
        progress = st.progress(0)
        saved_items = []
        for i, (mail, score, reasons) in enumerate(results, start=1):
            saved = archive_mail_and_attachments(conn, mail, current_company, archive_root)
            saved_items.append(saved)
            progress.progress(i / len(results))
        st.success(f"Scaricate e archiviate {len(saved_items)} email in {archive_root}.")
        for item in saved_items[:10]:
            st.write(f"📁 {item['folder']}")

    if results:
        st.subheader("Risultati: anteprima e sintesi intelligente")
        selected_uids: List[str] = []
        for idx, (mail, score, reasons) in enumerate(results):
            with st.expander(f"{idx + 1}. {mail.received_dt.strftime('%d/%m/%Y')} - {mail.sender} - {mail.subject} | Score {score}"):
                selected = st.checkbox("Seleziona per scaricare", key=f"sel_mail_{mail.uid}_{idx}")
                if selected:
                    selected_uids.append(mail.uid)
                st.markdown("**Motivi abbinamento:** " + (", ".join(reasons) or "abbinamento testuale"))
                st.markdown("**Sintesi:**")
                st.info(intelligent_summary(mail, current_company, use_ai=use_ai))
                st.markdown("**Anteprima contenuto:**")
                st.text_area("Corpo mail", value=short_text(mail.body_text, 3000), height=220, key=f"body_{mail.uid}_{idx}")
                if mail.attachments:
                    st.markdown("**Allegati:**")
                    for att in mail.attachments:
                        st.write(f"- {att.filename} ({att.content_type}, {att.size/1024:.1f} KB)")
                else:
                    st.caption("Nessun allegato.")

        if st.button("SCARICA EMAIL SELEZIONATE", type="primary"):
            if not selected_uids:
                st.warning("Seleziona almeno una email.")
            elif not REPORTLAB_AVAILABLE:
                st.error("Per creare i PDF delle email devi installare reportlab: pip install reportlab")
            else:
                by_uid = {mail.uid: mail for mail, _, _ in results}
                saved_items = []
                for uid in selected_uids:
                    saved_items.append(archive_mail_and_attachments(conn, by_uid[uid], current_company, archive_root))
                st.success(f"Archiviate {len(saved_items)} email selezionate.")
                for item in saved_items:
                    st.write(f"📁 {item['folder']}")

    st.divider()
    st.subheader("Regola archivio applicata")
    st.code(
        "financeplus_archivio/\n"
        "  MITTENTE/\n"
        "    AZIENDA/\n"
        "      MAIL_06_MAGGIO_2026.pdf\n"
        "      bilancio2025_06_MAGGIO_2026.pdf\n"
        "      visura_06_MAGGIO_2026.pdf",
        language="text",
    )

# -----------------------------------------------------------------------------
# Main
# -----------------------------------------------------------------------------

def require_access_password() -> bool:
    """Gate the app behind a password when ACCESS_PASSWORD is set in st.secrets.

    No-op (returns True immediately) when no secret is configured, so local
    Windows use stays password-free while a public Streamlit Cloud
    deployment can be locked down by setting ACCESS_PASSWORD in Settings > Secrets.
    """
    try:
        expected = st.secrets.get("ACCESS_PASSWORD", "")
    except Exception:
        expected = ""
    if not expected:
        return True
    if st.session_state.get("_access_ok"):
        return True
    st.title("🔒 Accesso protetto")
    pwd = st.text_input("Password di accesso", type="password")
    if st.button("Entra"):
        if pwd == expected:
            st.session_state["_access_ok"] = True
            st.rerun()
        else:
            st.error("Password errata.")
    return False


def main():
    setup_page()
    if not require_access_password():
        return
    _, archive_root, conn = sidebar_config()

    menu = st.sidebar.radio("Menu", [
        "Dashboard",
        "Nota",
        "Anagrafica",
        "Call / Video Call / Appuntamenti",
        "Cerca Azienda",
        "Report",
        "Calendario",
    ])

    if menu == "Dashboard":
        page_dashboard(conn)
    elif menu == "Nota":
        page_note(conn)
    elif menu == "Anagrafica":
        page_anagrafica(conn)
    elif menu == "Call / Video Call / Appuntamenti":
        page_call(conn)
    elif menu == "Cerca Azienda":
        page_cerca_azienda(conn, archive_root)
    elif menu == "Report":
        page_report(conn)
    elif menu == "Calendario":
        page_calendar(conn)


if __name__ == "__main__":
    main()
