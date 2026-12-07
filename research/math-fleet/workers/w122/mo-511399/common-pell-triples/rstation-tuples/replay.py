#!/usr/bin/env python3
"""Replay the source audit, the 600 finite group pools, and the positive control."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
os.chdir(base)
raw=gzip.decompress(base64.b64decode(Path('rstation-P41-sextuples.csv.gz.b64').read_bytes()))
assert hashlib.sha256(raw).hexdigest()=='9a504f9529051af716d06c4e970d2eb5f95a6c88118c8c33a7912991712e6ca7'
Path('rstation-P41-sextuples.csv').write_bytes(raw)
subprocess.run([sys.executable,'rstation-sextuple-audit.py'],check=True)
assert json.loads(Path('rstation-sextuple-audit.json').read_text())==json.loads(Path('source-audit-receipt.json').read_text())
subprocess.run(['g++','-O2','-std=c++17','rstation-group-search.cpp','-lgmpxx','-lgmp','-o','rstation-group-general'],check=True)
subprocess.run([sys.executable,'rstation-almost-prepare.py'],check=True)
subprocess.run(['./rstation-group-general','rstation-almost-input.tsv','rstation-almost-radius4','4'],check=True)
assert Path('rstation-almost-radius4-rows.tsv').read_bytes()==Path('almost-radius4-expected.tsv').read_bytes()
assert Path('rstation-almost-radius4-hits.tsv').read_bytes()==b''
assert Path('rstation-almost-radius4-skips.tsv').read_bytes()==b''
subprocess.run([sys.executable,'rstation-positive-control.py'],check=True)
print(json.dumps({'source_audit':'passed','almost_septuple_curves':600,'exact_row_replay':'passed','five_input_control':'passed'}))
