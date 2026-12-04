"""Verify the arithmetic and analytic hypotheses and both exact rank-specific lattices."""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction
import hashlib
import subprocess
import sys
import json
from analytic_bounds import verify
sys.set_int_max_str_digits(0)
p=ArgumentParser()
p.add_argument('--ratio',type=int, choices=(4,6,12), required=True)
a=p.parse_args()
ratio=a.ratio
here=Path(__file__).resolve().parent
case=here/f'r{ratio}'
source=here.parents[1]/f'c/remaining-real-periods/r{ratio}'
arith=here.parents[1]/f'general/ratio{ratio}-arch'
def load(path):return json.loads(path.read_text())
def run(args,receipt):
    out=subprocess.check_output([sys.executable,*args],cwd=here)
    assert out==receipt.read_bytes()
    return json.loads(out)
plan=run(["calculus.py"],here/"calculus.json")[str(ratio)]
bounds=verify(ratio)
assert bounds==load(here/"analytic_bounds.json")[str(ratio)]
h=load(arith/"heights.json")
assert h["canonical_minus_kummer_upper"]<100
assert max(h["twice_pole_height_lt"],h["twice_control_heights_lt"])<1000
assert Fraction(h["least_gram_eigenvalue_gt"])>=Fraction(1,10**6)
assert abs(h["basis_determinant"])==1
assert len(h["signed_trace_coordinates"])==plan["rank"]
assert any(v%5 for v in h["signed_trace_coordinates"])
rows=[]
results=[]
for digits,bits,B,name in [(512,208,10,"small"),((18000 if ratio==4 else 23000),plan["large_scale_bits"],plan["initial_row_lt_power10"],"large")]:
    path=source/f'periods{digits}.json'
    d=load(path)
    assert d["denominator_power_of_ten"]==digits
    rows.append([list(map(int,b))for row in d["two_point_logs_rows"]+d["real_period_columns"]for b in row])
    result=run(["lattice.py",str(path),"--ratio",str(ratio),"--bits",str(bits),"--bound-digits",str(B),
          "--transform",str(case/f'{name}_transform.json')],case/f'{name}.json')
    results.append(result)
f=10**((18000 if ratio==4 else 23000)-512)
assert len(rows[0])==len(rows[1])==2*(plan["rank"]+3)
for (a,b),(c,d) in zip(*rows,strict=True):assert a*f<=c<=d<=b*f
assert results[1]["strict_center_upper_power_ten"]<=7500
assert results[0]["strict_center_upper_power_ten"]==28
print(json.dumps({"ratio":ratio, "rank":plan["rank"],"full_basis_determinant":h["basis_determinant"],
   "initial_coefficient_abs_bound_power10":plan["initial_row_lt_power10"],
   "number_of_nested_enclosures":len(rows[0]),"large_nonzero_length_lower_power2":results[1]["norm_lower_power_two"],
   "intermediate_center_lt_power10":results[1]["strict_center_upper_power_ten"],
   "small_nonzero_length_lower_power2":results[0]["norm_lower_power_two"],"final_center_lt_power10":28},indent=2))
