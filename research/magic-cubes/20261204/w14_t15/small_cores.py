"""Primitive rectangles from the positive E_3465 rows of smallest projective height."""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations,product
from math import lcm,gcd,prod
from pathlib import Path
import sys
import json
from sympy import factorint
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'w14_cubic_trace/after10'))
from picard_t2_cross import group,roots
G=[tuple(map(F,p)) for p in [(1764,17388),(3276,173124),(18396,2494044)]]
rows=[]
for ns in product(range(-3,4),repeat=3):
    if any(ns):
        root=roots(group(ns,G),3465)
        if root and min(root)>0:
            rows.append((ns,root))
cores=[]
for left,right in combinations(rows,2):
    a,b=sorted((left,right),key=lambda r:r[1][0])
    roots4=a[1]+b[1]
    den=lcm(*(q.denominator for q in roots4))
    num=[int(q*den) for q in roots4]
    g=reduce(gcd,num)
    Z=[w//g for w in num]
    if len(set(Z))==4 and max(Z)<10**8:
        raw=Z[2]**3-Z[0]**3
        f=factorint(raw);h=int(prod(p**(e//3) for p,e in f.items()))
        cores.append((raw//h**3,h,Z,a[0],b[0],den,g))
cores.sort()
print("positive rows",len(rows),"small primitive cores",len(cores))
for core in cores[:30]:print(*core)
(here/'small_cores.json').write_text(json.dumps(cores,separators=(',',':'))+'\n')
