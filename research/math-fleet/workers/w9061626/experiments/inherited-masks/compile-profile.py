"""Reuse the exact native factor/rank preparation for an inherited-mask census."""
import hashlib
from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
src=(d/'generate_certs.cpp').read_bytes()
assert hashlib.sha256(src).hexdigest()=='6ed6340d35650a3cfadae4c6c10420f9b63958bd8d23efec01e65e811ae01d68'
s=src.decode()
head=s[:s.index('static bool dead(')]
valid=s[s.index('static bool allowable('):s.index('static const char digits')]
out=d/'inherited_anchor.cpp'
out.write_text(head+valid+(d/'inherited_anchor.cpp.inc').read_text())
subprocess.run(['g++','-std=c++20','-O3',str(out),'-o',str(d/'inherited-anchor')],check=True)
