from collections import Counter,defaultdict
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from subprocess import run
import json
from orbits import models

root=Path(__file__).resolve().parent
bound=150
oracle={}
for a,b,c in combinations(range(1,bound+1),3):
    if gcd(a,b,c)>1:continue
    k,rem=divmod((a+b+c)**2-4*(a*b+a*c+b*c),a*b*c)
    if rem==0:oracle[a,b,c]=k
all_models=dict((abc,k) for k,abc in models(bound,isqrt(bound)))
for t in range(3,isqrt(bound)+2):
    abc=1,t,(t-1)**2
    if abc[-1]<=bound:
        if abc in all_models:assert all_models[abc]==t-4
        all_models[abc]=t-4
assert oracle==all_models
serialized=''.join(f'{k} {a} {b} {c}\n' for (a,b,c),k in sorted(oracle.items()))
control=run([str(root/'scan'),'1000'],input=serialized,text=True,capture_output=True,check=True)
observed={tuple(map(int,line.split())) for line in control.stdout.splitlines()}
expected=set()
for (a,b,c),k in oracle.items():
    for x in range(1,1001):
        q=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(q)
        if q==y*y:expected.add((k,a,b,c,x,y))
assert expected==observed
print(json.dumps(dict(all_primitive_invariant_models_through_150=len(oracle),
  independent_square_tests=len(oracle)*1000,recovered_control_marks=len(expected),
  control_includes_torsion=(0,1,4,9,1,10) in expected),indent=2))
