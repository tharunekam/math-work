"""Height reduction for a period relation with pole coefficient bounded by the index."""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
from lattice import vectors, bound, discover
p=argparse.ArgumentParser()
p.add_argument("periods",type=Path)
p.add_argument("--bits",type=int,required=True)
p.add_argument("--coefficient-digits",type=int,required=True)
p.add_argument("--index-digits",type=int,required=True)
p.add_argument("--transform",type=Path,required=True)
p.add_argument("--gp")
a=p.parse_args()
rows=vectors(a.periods,a.bits,9)
if a.gp:
    a.transform.write_text(json.dumps(discover(rows,a.gp),separators=(",",":"))+"\n")
minimum=bound(rows,json.loads(a.transform.read_text()))
B=10**a.coefficient_digits
S=10**a.index_digits
assert minimum**2>(9+2*10**2)*B**2
cap=isqrt((56*S*(1<<a.bits)+B-1)//B)+1
print(json.dumps({"quantified_index_upper_power10":a.index_digits,"coefficient_upper_power10":a.coefficient_digits,
                  "pole_coefficient_count":1,"minimum_norm_lower_power_two":minimum.bit_length()-1,
                  "scale_bits":a.bits,"center_cap_strict_power10":len(str(cap)),
                  "input_sha256":hashlib.sha256(a.periods.read_bytes()).hexdigest(),
                  "transform_sha256":hashlib.sha256(a.transform.read_bytes()).hexdigest()},indent=2))
