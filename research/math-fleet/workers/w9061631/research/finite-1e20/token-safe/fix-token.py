"""Apply the exact whitespace fix for Mathlib's global <m matroid notation."""
import sys
from pathlib import Path
src,dst=map(Path,sys.argv[1:])
data=src.read_bytes()
assert data.count(b'108<modulus')==1 and data.count(b'0<m')==2
result=data.replace(b'108<modulus',b'108 < modulus').replace(b'0<m',b'0 < m')
assert result.replace(b'108 < modulus',b'108<modulus').replace(b'0 < m',b'0<m')==data
dst.write_bytes(result)
