from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'root'))
import fixed_ratio_selmer as s

from sympy import factorint, isprime
from math import prod
def split(k):
    factors=sorted((int(q),int(m)) for q,m in factorint(k).items())
    assert prod(q**m for q,m in factors)==k and all(q<2**64 and isprime(q) for q,m in factors)
    return factors
s.factor_exact=split
L=[226456877,1023254724,1426725294]
a,b=L[1]**3-L[0]**3,L[2]**3-L[1]**3
target=s.cube_free(a*b*(a+b))[0]
old=[s.cube_free(x)[0] for x in (a,b,a+b,target)]
params=[3465,*old,*[z[0] for z in json.loads((here/'small_cores.json').read_text())]]
for k in dict.fromkeys(params):
    row=s.certificate(k);print(k,'rank upper',row['rank_upper_bound'],'columns/rows/matrix rank',len(row['columns']),len(row['matrix']),row['matrix_rank'])
