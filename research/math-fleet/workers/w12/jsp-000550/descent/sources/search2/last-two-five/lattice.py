"""Verified rank-four Jacobian lattice reduction including the exact control-subgroup exponent."""
import argparse
import importlib.util
import os,sys
from pathlib import Path
from math import isqrt
import json
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('certified_gso',here.parent/'ratio2-arch-lll/lattice.py')
helper=importlib.util.module_from_spec(s);s.loader.exec_module(helper)
p=argparse.ArgumentParser()
p.add_argument('case',type=int,choices=(3,43));p.add_argument('stage',choices=('large','small'))
p.add_argument('--gp');a=p.parse_args()
case=here/f'r{a.case}'
digits=12000 if a.case==3 else 18000
bits,B=(34000,2000) if a.stage=='large' else (96,5)
S=3 if a.case==43 else 1
path=case/f'periods{digits}.json'
if a.stage=='small':path=case/'periods512.json'
data=json.loads(path.read_text())
rows=data['two_point_logs_rows']
if a.case==43:rows=rows[:4]+[rows[-1]] # finite t=-1,+1,-2,+2; no infinity column
rows=rows+list(zip(*data['real_period_columns']))
assert len(rows)==7
den=10**data['denominator_power_of_ten'];Q=1<<bits;cols=[]
for i,row in enumerate(rows):
    coords=[]
    for lo,hi in row:
        l,h=int(lo),int(hi);assert 0<=h-l<=2
        v=(Q*(l+h)+den)//(2*den)
        assert max(abs(Q*l-den*v),abs(Q*h-den*v))<=den
        coords.append(v)
    cols.append([int(i==j) for j in range(7)]+coords)
tr=case/(a.stage+'_transform.json')
if a.gp:tr.write_text(json.dumps(helper.reducer(a.gp,cols),separators=(',',':'))+'\n')
minimum=helper.verify(cols,json.loads(tr.read_text()))
assert minimum>12*10**B
upper=isqrt((10*S*Q+10**B-1)//10**B)+1
print(json.dumps({"case":a.case,"stage":a.stage,"scale_bits":bits,"nonzero_length_lower_power2":minimum.bit_length()-1,
 "pole_coefficient_upper":S, "coefficients_upper_power10":B,"center_lt_power10":len(str(upper))},indent=2))
