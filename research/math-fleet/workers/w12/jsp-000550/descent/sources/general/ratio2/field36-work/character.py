"""Verify the residual degree-sixteen character and its mod-two projector."""
from pathlib import Path
from collections import Counter
from functools import reduce
from operator import xor
import json

folder = Path(__file__).resolve().parent
source = (folder.parent / "norm_relations.py").read_text()
exec(source[:source.index("chosen=[];seen=set()")])
# Pair × outer point is the degree-36 transitive set.
h36 = points[0] & outers[0]
def fixed_chars(h):
    reps, act = cosets(h)
    return [sum(i == j for i, j in enumerate(row)) for row in act]
ks = {k: fixed_chars(h) for k,h in (("six",points[0]),("outer",outers[0]),
    ("ten",part3[0]),("twenty",part3[0]&even),("pair",duads[0]),
    ("match",matchst[0]),("marked",mark),("thirtysix",h36))}
sign=[1 if g in even else -1 for g in range(n)]
st=[m-a-b+1 for m,a,b in zip(ks["marked"],ks["pair"],ks["match"])]
assert len(h36)==20 and st[0]==16 and sum(x*x for x in st)==720
assert all(v==a+b-1+s*(c-1)+d for v,a,b,s,c,d in zip(
    ks["thirtysix"],ks["six"],ks["outer"],sign,ks["ten"],st))
assert all(t == a+s*a for t,a,s in zip(ks["twenty"],ks["ten"],sign))
# A virtual character of norm one and positive degree is irreducible.
def project_info(h,group_names):
    re,ac=cosets(h)
    col=reduce(xor,(1<<ac[g][0] for g in range(n) if st[g]%2),0)
    # Coefficients 1/45 reduce to 1 in F2. Verify direct-summand rank and idempotence.
    actioncols=[reduce(xor,(1<<ac[r][j] for j in range(len(re)) if col>>j&1),0) for r in re]
    def apply(v):
        return reduce(xor,(actioncols[j] for j in range(len(re)) if v>>j&1),0)
    assert all(apply(c)==c for c in actioncols)
    basis={}
    for c in actioncols:addrow(c,0,basis)
    assert len(basis)==16
    entries=[];piv={}
    for name,J in group_names:
        rj,aj=cosets(J)
        for i,U in enumerate(orbits(h,aj)):
            for j,V in enumerate(orbits(J,ac)):
                vec=reduce(xor,(bitset(ac[rj[d]][t] for t in V) for d in U),0)
                if vec:
                    ix=len(entries);entries.append([name,i,j,vec]);addrow(vec,1<<ix,piv)
    def solve(vec):
        mask=elim(vec,piv)
        return None if mask is None else [t for i,t in enumerate(entries) if mask>>i&1]
    return dict(degree=len(re),st_projector_rank=len(basis),supported_at=col.bit_count(),small_correspondence_rank=len(piv),st_from_small=solve(col),other_from_small=solve(col^1))
names=[("one",allg),("six",points[0]),("outer",outers[0]),("ten",part3[0]),("quad",even),("twenty",part3[0]&even),("pair",duads[0]),("matching",matchst[0])]
info={key:project_info(H,names) for key,H in (("marked45",mark),("source36",h36))}
assert info["marked45"]["other_from_small"] is not None
assert all(z["st_from_small"] is None for z in info.values())
D2=10180;D6=407200000;DO6=26374445800000;D10=26374445800000000000
D20=2**30*5**22*509**10;D36=2**56*5**38*509**18
num=D36*D10*D2; den=D6*DO6*D20
C,rem=divmod(num,den);assert not rem and C==2**26*5**18*509**8
from math import isqrt
assert isqrt(C)**2==C
out=dict(steinberg_character_value_counts=sorted(Counter(st).items()),degrees=info,
    conductor=C,conductor_sqrt=isqrt(C),field_discriminants_abs=[D2,D6,DO6,D10,D20,D36])
def orbital_columns(from_h,to_h,select):
    rr,aa=cosets(from_h);r2,a2=cosets(to_h)
    orbit=list(orbits(from_h,a2))[select]
    return [bitset(a2[r][k] for k in orbit) for r in rr]
def apply_columns(cols,v):
    return reduce(xor,(c for i,c in enumerate(cols) if v>>i&1),0)
def compose(a,b):
    return [apply_columns(a,col) for col in b]
def central(h):
    rr,aa=cosets(h)
    return [reduce(xor,(1<<aa[g][i] for g in range(n) if st[g]%2),0) for i in range(len(rr))]
p45=central(mark);p36=central(h36)
maps_ab=[]
for i,U in enumerate(orbits(mark,cosets(h36)[1])):
    a=compose(p36,compose(orbital_columns(mark,h36,i),p45))
    if not any(a):continue
    for j,V in enumerate(orbits(h36,cosets(mark)[1])):
        b=compose(p45,compose(orbital_columns(h36,mark,j),p36))
        if compose(b,a)==p45 and compose(a,b)==p36:
            maps_ab.append(dict(a_orbit=i,b_orbit=j,a_first_column=a[0],b_first_column=b[0]))
assert maps_ab
out["reciprocal_projected_transfer"]=maps_ab[0]
(folder/"character.json").write_text(json.dumps(out,indent=2)+"\n")
print('RECIPROCAL',maps_ab[0])
