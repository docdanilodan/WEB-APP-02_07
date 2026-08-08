@echo off
cd /d "%~dp0"
python -m pip install --upgrade pip
python -m pip install -r requirements_financeplus_dashboard.txt
streamlit run FinancePlus_Dashboard_Cerca_Azienda.py
pause
