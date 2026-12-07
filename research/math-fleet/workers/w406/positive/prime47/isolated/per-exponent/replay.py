"""Independently check the twelve priced rows and every finite exponent slice from the emitted Lean source."""
import functools
import hashlib
import itertools
import json
import math
import re
from pathlib import Path
from fractions import Fraction as Q

root=Path(__file__).resolve().parent
text=(root/'Sliced103.lean').read_text()
slices=json.loads((root/'slices.json').read_text())
@functools.lru_cache(None)
def prime(q):
    return q>1 and all(q%d for d in range(2,math.isqrt(q)+1))
def factors(s): return tuple(map(int,s.split(',')))
def parse_price(s):
    const=re.fullmatch(r'fun _ => \((\d+)/(\d+) : ℚ\)',s)
    if const:return {},Q(int(const[1]),int(const[2]))
    den=re.search(r' : ℚ\) / (\d+)$',s)
    otherwise=re.search(r'else (\d+)\) : ℚ\)',s)
    assert den and otherwise,s
    d=int(den[1])
    return {int(f):Q(int(a),d) for f,a in re.findall(r'if f = (\d+) then (\d+)',s)},Q(int(otherwise[1]),d)
meta=[]
family={}
for ix,row in enumerate(slices['rows']):
    xs=factors(re.search(r'private abbrev xs'+str(ix)+r' : Finset ℕ := \{([^}]+)\}',text)[1])
    rate=Q(re.search(r'^private abbrev rate'+str(ix)+r' : ℚ := ([\d/]+)$',text,re.M)[1])
    prices,default=parse_price(re.search(r'^private abbrev cost'+str(ix)+r' : ℕ → ℚ := (.+)$',text,re.M)[1])
    z,H,e=map(int,re.search(r'private noncomputable def checkedAt'+str(row['original_state'])+r'.*?Or.inr ⟨(\d+),(\d+),(\d+),',text,re.S).groups())
    l,b,c,D=[row[k] for k in ['l','b','c','D']]
    family[l+1,b,c,D,xs]=ix
    meta.append((l,b,c,D,xs,z,H,e,rate,prices,default))
edges=[]; totals={"pricing":0,"special":0,"mersenne":0,"slices":0,"visited":0};margins=[]
for ix,(l,b,c,D,xs,z,H,e,rate,w,default) in enumerate(meta):
    weight={f:w.get(f,default) for f in xs}
    K=3**(c+1)*math.prod(xs)
    assert e>=2 and H>=2 and Q(D,2*K)<=1 and min([rate,*weight.values()])>=Q(2,H-1)
    margin=1-Q(D,2*K)-Q(1,2**100)-Q(1,max(2097153,min(H,6*z-1)))-Q(8,3*(2**e-2))-(c*rate+sum(weight.values()))
    assert margin>0;margins.append(str(margin))
    for k in range(e):
        q=(1<<k)-1
        assert q<z or q in (23,137,547) or not prime(q)
        totals["mersenne"]+=1
    for Ulen in range(len(xs)+1):
        for U in itertools.combinations(xs,Ulen):
            prod=math.prod(U)
            for j in range(c+2):
                for k in range(max((z+1).bit_length(),(H+1).bit_length())):
                    q=(1<<k)*(3**j)*prod-1
                    if k==1 and j and min(b+1,z)<=q<=max(z-1,H) and q%2097152==1:
                        assert not prime(q);totals["special"]+=1
                    if j>c: continue
                    totals["visited"]+=1
                    if k and z<=q<=H and (j or U) and prime(q):
                        assert Q(2,q-1)<=j*rate+sum(weight[f] for f in U);totals["pricing"]+=1
                    if k and b<q<z and q not in (23,137,547) and prime(q):
                        state=(l,q,c-j,D*(1<<k),tuple(sorted({q}|(set(xs)-set(U)))))
                        edges.append((ix,family[state]))
    for d,n in slices['rows'][ix]['slices'].items():
        assert sum(1 for _ in re.finditer(fr'private noncomputable def cert{ix}_{d}_\d+_\d+ ',text))==n
        totals["slices"]+=n
assert len(edges)==11 and sorted(j for _,j in edges)==list(range(1,12))
print(json.dumps({"source_sha256":hashlib.sha256(text.encode()).hexdigest(),"states":len(meta),
                  "edges":edges,"strict_margins":margins,**totals},indent=2))
