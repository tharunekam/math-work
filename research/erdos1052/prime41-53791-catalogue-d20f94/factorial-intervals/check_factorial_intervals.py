"""Verify half-open factorial product blocks by two exact algorithms."""
import argparse
import hashlib
import json
import math
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("certificate", type=Path, help="factorial-crosscheck.json")
parser.add_argument("blocks", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
source = args.certificate.read_bytes()
data = json.loads(source)
modulus = int(data["large_product"])
end = data["integer_square_root"]
width = 32768

def balanced(first, count):
    if count <= 256:
        return math.prod(range(first, first+count)) % modulus
    left = count // 2
    return (balanced(first,left) * balanced(first+left,count-left)) % modulus

blocks = []
total = 1
for start in range(0,end,width):
    count = min(width, end-start)
    residue = balanced(start+1, count)
    sequential = 1
    for k in range(start+1, start+count+1):
        sequential = (sequential * k) % modulus
    if residue != sequential:
        raise ValueError(f"Product algorithms disagree at {start=}")
    end_value = start + count
    parts = []
    pos = start
    partial_product = 1
    for k in reversed(range(count.bit_length())):
        if not (count & (1 << k)):
            continue
        delta = 1 << k
        part = balanced(pos+1, delta)
        partial_product = (partial_product * part) % modulus
        parts.append({"start":pos, "k":k, "end":pos+delta, "product_mod":str(part)})
        pos += delta
    if pos != end_value or partial_product != residue:
        raise ValueError("Dyadic decomposition disagrees with the scalar residue")
    total = (total * residue) % modulus
    blocks.append({"start":start, "end":end_value, "count":count, "block_product_mod":str(residue),
                   "factorial_mod_end":str(total), "dyadic_parts":parts})
if total != int(data["factorial_mod_product"]) or math.gcd(total,modulus) != 1:
    raise ValueError("Combined residues do not give the coprime factorial certificate")
payload = {"certificate_sha256":hashlib.sha256(source).hexdigest(),
           "interval_convention":"start < k <= start + count",
           "block_width":width,"factorial_argument":end,"modulus":str(modulus),
           "combined_residue":str(total),"gcd":1,"blocks":blocks}
encoded = json.dumps(payload, indent=2) + "\n"
if args.check:
    if args.blocks.read_text() != encoded:
        raise ValueError("Block certificate differs")
else:
    args.blocks.write_text(encoded)
print(len(blocks),blocks[-1]["count"],hashlib.sha256(encoded.encode()).hexdigest())
