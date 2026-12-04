"""Check the rank-six full basis and variable-index branches."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json
import subprocess
import sys
from analytic_bounds import verify
from lattice import determinant

sys.set_int_max_str_digits(0)
p=ArgumentParser()
p.add_argument('--ratio',type=int,choices=[6,12],required=True)
p.add_argument('--gp',help='Also reconstruct the independent projective polynomial certificate for 12.')
a=p.parse_args()
r=a.ratio
here=Path(__file__).resolve().parent
case=here/f'r{r}'
period=here.parents[1]/f'c/remaining-real-periods/r{r}'
arithmetic=here.parents[1]/f'general/ratio{r}-arch'
def read(p):return json.loads(p.read_text())
def run(args,receipt):
    out=subprocess.run([sys.executable,*args],cwd=here,capture_output=True,check=True)
    if out.stderr:raise RuntimeError(out.stderr.decode())
    assert out.stdout==receipt.read_bytes()
    return json.loads(out.stdout)
C=run(["calculus.py"],here/"calculus.json")[str(r)]
assert (C["large_scale_bits"],C["initial_row_lt_power10"])==(60000,3200)
assert verify(r)==read(here/"analytic_bounds.json")[str(r)]
fixed=read(arithmetic/"heights.json")
assert max(fixed["twice_control_heights_lt"],fixed["twice_pole_height_lt"])<1000
assert fixed["canonical_minus_kummer_upper"]<100
assert F(fixed["least_gram_eigenvalue_gt"])>=F(1,10**6)
def periodcells(num):
    d=read(period/f'periods{num}.json')
    assert d["denominator_power_of_ten"]==num
    return [list(map(int,b))for row in d["two_point_logs_rows"]+d["real_period_columns"]for b in row]
u=periodcells(512);v=periodcells(23000);scale=10**(23000-512)
assert len(u)==len(v)==18
assert all(lo*scale<=a<=b<=hi*scale for (lo,hi),(a,b)in zip(u,v,strict=True))
def full_stage(num,name,bits,B):
    return run(["lattice.py",str(period/f'periods{num}.json'),"--ratio",str(r),"--bits",str(bits),
                "--bound-digits",str(B),"--transform",str(case/f'{name}_transform.json')],case/f'{name}.json')
if r==6:
    m=read(here.parents[1]/'root/next-ratios/basis6.json')
    assert m["rank"]==6 and abs(determinant(m["rows"]))==1
    assert [sum(x*y for x,y in zip(m["trace_chosen"],c)) for c in zip(*m["rows"])]==m["trace_magma"]
    assert any(z%5 for z in m["trace_chosen"])
    big=full_stage(23000,"large",60000,3200)
    small=full_stage(512,"small",208,10)
    assert big["strict_center_upper_power_ten"]<7500 and small["strict_center_upper_power_ten"]==28
    result={"coefficient":6,"index":1,"nested_enclosures":18,"large_norm_lower_bits":big["norm_lower_power_two"],
            "large_center_bound_power10":big["strict_center_upper_power_ten"],
            "small_norm_lower_bits":small["norm_lower_power_two"], "final_center_lt_power10":28}
else:
    assert fixed["index_upper_strict_power10"]<=31
    if a.gp:
        run(["projective.py","--ratio","12","--gp",a.gp],case/"projective.json")
    independent=run(["index12.py"],case/"index.json")
    assert independent["index_upper_power10"]==130
    plan=[]
    for size,bits,mediumB,mediumD in [(31,720,41,512),(130,2400,140,23000)]:
        assert F(5,2)*size<=325
        assert 10+325+24500*10**6087+5*10**6087*(2+6087*F(5,2))+1 <10**6093
        assert 10**(2*size)*200000000**2*(1+10**6093)<10**6400
        assert 56*10**size*(1<<60000)<10**18200
        ans=[]
        for b,B,D,tr,stage in [(60000,3200,23000,"large_transform.json","large"),
                               (bits,mediumB,mediumD,f"index{size}-medium-transform.json","medium")]:
            ans.append(run(["variable_stage.py",str(period/f'periods{D}.json'),"--bits",str(b),
                         "--coefficient-digits",str(B),"--index-digits",str(size),"--transform",str(case/tr)],
                        case/f'index{size}-{stage}.json'))
        assert ans[0]["center_cap_strict_power10"]<7500
        plan.append({"index_strict_upper_power10":size, "large_norm_lower_bits":ans[0]["minimum_norm_lower_power_two"],
                     "intermediate_center_lt_power10":ans[0]["center_cap_strict_power10"],
                     "medium_norm_lower_bits":ans[1]["minimum_norm_lower_power_two"],
                     "final_center_lt_power10":ans[1]["center_cap_strict_power10"]})
    assert [x["final_center_lt_power10"]for x in plan]==[105,358]
    result={"coefficient":12,"uses_full_integral_basis":False,"nested_enclosures":18,"branches":plan}
print(json.dumps(result,indent=2))
