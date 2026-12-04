"""Exact replay of both one-real-coordinate lattices on all four squared-center cubics."""
from ast import literal_eval
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
curves=here.parents[1]/"c/length6-real-periods"
arith=here.parents[1]/"general/length6-arch"
def run(args,reference):
    result=subprocess.run([sys.executable,*args],cwd=here,capture_output=True,check=True)
    if result.stderr:raise RuntimeError(result.stderr.decode())
    assert result.stdout==reference.read_bytes()
    return json.loads(result.stdout)
def read(path):return json.loads(path.read_text())
calc=run(["cutoff.py"],here/"cutoff.json")
assert calc["initial_coeff_lt_power10"]==500 and calc["medium_coeff_lt_power10"]==13
direct=(arith/'mw-direct-trace.txt').read_text()
basis=read(curves/'basis.json')
trace=read(arith/'trace.json')
heights=read(arith/'heights.json')
out=[]
for idx,(name,a,b) in enumerate([("2",1,2),("5",1,5),("10",1,10),("5over2",2,5)]):
    case=here/f'r{name}';src=curves/f'r{name}'
    # Arithmetic and analytic packets use different coefficient orders.
    t=next(v for v in trace if (v["a"],v["b"])==(a,b))
    assert t["model"]==[-8*a*b,5*a*a*b*b,a*a*b*b*(9*b*b+32*a*b+9*a*a)]
    w=t["trace_witness"]
    assert w["order"]%3==0 and w["reduced_multiple"]!=None
    chunk=direct.split(f"LENGTH6 [ {a}, {b} ]",1)[1].split("LENGTH6",1)[0]
    assert "FLAGS true true GROUP [ 0, 0, 0 ]" in chunk
    row=re.search(r"BASIS \[ ([^\]]+) \]",chunk).group(1)
    coords=[list(map(int,v))for v in re.findall(r"<(-?\d+), (-?\d+)>",row)]
    assert coords==basis[name] and len(coords)==3
    h=next(v for v in heights if (v["a"],v["b"])==(a,b))
    assert [[int(z) for z in row]for row in h["basis"]]==coords
    assert max(h["twice_controls_height_lt"],h["twice_pole_height_lt"])<10**6
    assert Fraction(h["gram_lower"])>Fraction(1,10**6)
    assert h["finite_point_height"]==["2logX+log1200",h["upper"]]
    assert 8+h["upper"]<1000
    assert any(z%3 for z in h["trace_coordinates"])
    logs=[];results=[]
    for digits,stage,q,B in [(512,'small',280,13),(4500,'large',12000,500)]:
        p=src/f'periods{digits}.json';d=read(p)
        assert d['denominator_power_of_ten']==digits
        den=10**digits
        u=[row[0] for row in d["two_point_logs_rows"]]+[d["real_period_columns"][0][0]]
        assert len(u)==5
        def magnitude(v):
            lo,hi=map(int,v);assert 0<=hi-lo<=2
            return Fraction(max(abs(lo),abs(hi)),den)
        inv=magnitude(d["inverse_real_period_matrix"][0][0])
        M=magnitude(d["canonical_2theta_hermitian_matrix"][0][0])
        assert inv<1000 and M<10**6 and max(map(magnitude,u))<1000
        assert all(M*magnitude(v)**2<10**6 for v in u)
        logs.append([list(map(int,v))for v in u])
        rr=run(["lattice.py",str(p),"--bits",str(q),"--bound-digits",str(B),
                "--transform",str(case/f'{stage}_transform.json')],case/f'{stage}.json')
        results.append(rr)
    fac=10**(4500-512)
    for (a0,b0),(a1,b1) in zip(*logs,strict=True):
        assert a0*fac<=a1<=b1<=b0*fac
    assert results[1]["squared_center_lt_power10"]<3120
    assert results[0]["doubled_center_lt_power10"]==37
    out.append({"coefficient":name,"actual_full_basis":coords,"trace_reduction_prime":w["prime"],
                "nested_period_intervals":len(logs[0]),"high_norm_lower_binary_exponent":results[1]["nonzero_length_lower_power2"],
                "first_squared_center_lt_power10":results[1]["squared_center_lt_power10"],
                "small_norm_lower_binary_exponent":results[0]["nonzero_length_lower_power2"],
                "final_squared_center_lt_power10":results[0]["squared_center_lt_power10"],
                "final_doubled_center_lt_power10":results[0]["doubled_center_lt_power10"]})
print(json.dumps(out,indent=2))
