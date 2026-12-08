"""Export packed discrete-log ranks verbatim from the pinned public parent source."""
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

sys.set_int_max_str_digits(0)
source = Path(sys.argv[1])
if source.suffix == ".gz":
    lean = json.loads(gzip.decompress(source.read_bytes()))["parent"]
else:
    lean = source.read_text()
blob = hashlib.sha1(f"blob {len(lean.encode())}\0".encode() + lean.encode()).hexdigest()
print(f"rank source git blob {blob}",file=sys.stderr)
for prime, body in re.findall(r"private def tables(\d+) : List .*? :=\s*\[(.*?)\]",lean,re.S):
    for modulus, period, packed in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)",body):
        value=int(packed)
        m=int(modulus)
        ranks=[(value>>(11*i))&2047 for i in range(m)]
        print(prime,modulus,period,*ranks)
