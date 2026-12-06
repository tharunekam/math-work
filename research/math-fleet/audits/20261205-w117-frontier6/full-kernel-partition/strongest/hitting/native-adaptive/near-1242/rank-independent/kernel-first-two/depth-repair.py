"""Use the authenticated historical coverage driver and corrected cut partition."""
from pathlib import Path
import hashlib
import runpy
p=Path(__file__).resolve().parent
old=p/'kernel.py'
emitter=p.parents[3]/'direct-1200-1800/emit_signed.py'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='5cbc9efce3351b6679fdac6eada1265c48eace993e79d774b328fdea4bd266f6'
assert hashlib.sha256(emitter.read_bytes()).hexdigest()=='3a1c278a17c78e1085651ec54510aa3553b50ac984150fd8ce9ba797f5a92cd3'
runpy.run_path(str(old),run_name='__main__')
