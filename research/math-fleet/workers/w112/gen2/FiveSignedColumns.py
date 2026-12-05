from itertools import combinations, product
from math import gcd
import runpy
from pathlib import Path
D=runpy.run_path(str(Path(__file__).with_name('VerifyUnitProfiles.py')))['determinant']
from collections import Counter
import sys
b=int(sys.argv[1])
if not 2 <= b <= 5:
    raise ValueError('This exhaustive check is scoped to two through five columns.')
pairs=list(combinations(range(b),2))
supports=[]
for mask in range(1,1<<b):
    if mask.bit_count()<2:continue
    pm=sum(1<<j for j,(i,k) in enumerate(pairs) if mask>>i&1 and mask>>k&1)
    supports.append((mask,pm))
def rank(masks):
    piv={}
    for x in masks:
        while x:
            p=x.bit_length()-1
            if p in piv:x ^= piv[p]
            else:piv[p]=x;break
    return len(piv)
def go(i,used,rows):
    if len(rows)>=b and rank(rows)==b:
        potential.append(tuple(rows))
    for j in range(i,len(supports)):
        m,p=supports[j]
        if not used&p:go(j+1,used|p,rows+[m])
potential=[]
go(0,0,[])
classified=Counter()
for supports in potential:
    parent=list(range(b))
    def repr(i):
        while parent[i]!=i:
            i=parent[i]
        return i
    fixed,free=[],[]
    for j,s in enumerate(supports):
        p=(s&-s).bit_length()-1
        for v in range(p+1,b):
            if not(s>>v&1):
                continue
            a,c=repr(p),repr(v)
            edge=(j,v)
            if a!=c:
                parent[a]=c
                fixed.append(edge)
            else:
                free.append(edge)
    for signs in product((-1,1), repeat=len(free)):
        rows=[[int(bool(s>>v&1)) for v in range(b)] for s in supports]
        for (j,v),sgn in zip(free,signs):
            rows[j][v]=sgn
        common=0
        for chosen in combinations(rows,b):
            det=abs(D(chosen))
            if det==1:
                classified["unit"]+=1
                break
            common=gcd(common,det)
        else:
            if common==1:
                print({"unsupported":rows})
                raise SystemExit(1)
            classified["nonprimitive"]+=1
print({"columns":b, "binary_full_supports":len(potential), "classified":dict(classified)})
