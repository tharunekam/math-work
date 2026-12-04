"""Exact rank-five, one-real-coordinate elliptic logarithm lattice."""
import argparse
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
import tempfile
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("exact_gso",here.parent/"ratio2-arch-lll/lattice.py")
det_module=importlib.util.module_from_spec(spec)
spec.loader.exec_module(det_module)
det=det_module.determinant

def build(periods,q):
    d=json.loads(periods.read_text())
    den=10**d['denominator_power_of_ten']
    logs=d['two_point_logs_rows']
    periods=d['real_period_columns']
    assert len(logs)==4 and all(len(row)==1 for row in logs)
    assert len(periods)==1 and len(periods[0])==1
    cells=[v[0] for v in logs]+[periods[0][0]]
    cols=[]
    for i,pair in enumerate(cells):
        a,b=map(int,pair)
        assert 0<=b-a<=2
        t=((a+b)*(1<<q)+den)//(2*den)
        assert max(abs(a*(1<<q)-den*t),abs(b*(1<<q)-den*t))<=den
        cols.append([int(i==j)for j in range(5)]+[t])
    return cols

def discover(cols,gp):
    mat="["+";".join(",".join(map(str,row))for row in zip(*cols))+"]"
    with tempfile.TemporaryDirectory()as t:
        g=Path(t)/'lll.gp';g.write_text(f'B={mat};T=qflll(B);print(vector(5,i,Vec(T[,i])));\n')
        r=subprocess.run([gp,'-fq','-s','150M',str(g)],capture_output=True,text=True,check=True)
        if r.stderr:raise RuntimeError(r.stderr)
    return json.loads(r.stdout)

def verify(cols,T):
    assert len(T)==5 and all(len(k)==5 for k in T) and abs(det(T))==1
    b=[[sum(x*y for x,y in zip(row,col))for col in zip(*cols)]for row in T]
    H=[[sum(x*y for x,y in zip(v,w))for w in b]for v in b]
    dd=[1]+[det([row[:k]for row in H[:k]])for k in range(1,6)]
    assert all(z>0 for z in dd)
    return isqrt(min(x//y for x,y in zip(dd[1:],dd)))

def main():
    a=argparse.ArgumentParser()
    a.add_argument('periods',type=Path)
    a.add_argument('--bits',type=int,required=True)
    a.add_argument('--bound-digits',type=int,required=True)
    a.add_argument('--transform',type=Path,required=True)
    a.add_argument('--gp')
    p=a.parse_args();cols=build(p.periods,p.bits)
    if p.gp:p.transform.write_text(json.dumps(discover(cols,p.gp),separators=(',',':'))+'\n')
    low=verify(cols,json.loads(p.transform.read_text()))
    B=10**p.bound_digits
    assert low**2>41*B**2
    # Five horizontal components <=B and the residual <=5B+8Q/X<=6B.
    # X is the squared doubled center, ordinary doubled center sqrt(X).
    Xcap=(8*(1<<p.bits)+B-1)//B
    return dict(scale_bits=p.bits,coefficient_bound_power10=p.bound_digits,nonzero_length_lower_power2=low.bit_length()-1,
             squared_center_lt_power10=len(str(Xcap)),doubled_center_lt_power10=len(str(isqrt(Xcap)+1)),
             periods_sha256=hashlib.sha256(p.periods.read_bytes()).hexdigest(),
             transform_sha256=hashlib.sha256(p.transform.read_bytes()).hexdigest())
if __name__=='__main__':print(json.dumps(main(),indent=2))
