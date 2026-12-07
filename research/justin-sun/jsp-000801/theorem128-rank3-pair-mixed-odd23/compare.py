import re,sys,collections,hashlib,math
from pathlib import Path
from itertools import product
K=int(sys.argv[1]); assert K in (1,3,5,7,9,11)
a,b=(Path(x).read_text().splitlines() for x in sys.argv[2:])
clean=lambda l: re.sub(r' nodes=\d+','',l)
assert len(a)==len(b)
assert [clean(l) for l in a]==[clean(l) for l in b]
rows={tuple(map(int,l.split()[:4])):l.split()[-1] for l in a}
assert len(rows)==len(a)
counts=collections.Counter(rows.values())
assert set(counts)<= ({'degenerate','complement','covered','graph=excluded','hit=0','hit=1'} | {f'covered{k}' for k in range(1,12,2)} | {f'covered13-{k}' for k in range(2,13,2)}),counts
# Independent inverse lift, bounded directly by the coordinate image of the short box.
inventory=set(); complements=set()
for p,q,r,s in product(range(25+3*K),range(-15,16),range(7),range(7)):
    z=(p,q,r,s)
    if r>s or math.gcd(*z)!=1 or next(x for x in z if x)<0 or sum(z)%2: continue
    # Bound the multiplier using a nonzero coordinate. Exact inverse lift:
    # g*z=(2*t-K*u,2*v-3*u,2*w,2*h).
    gmax=min(m//abs(x) for x,m in zip(z,(24+3*K,15,6,6)) if x)
    for g in range(1,gmax+1):
        if g*r%2 or g*s%2: continue
        for u in range(-3,4):
            t=g*p+K*u; v=g*q+3*u
            if t%2==0 and v%2==0 and abs(t)<=24 and abs(v)<=6:
                inventory.add(z)
                if t==0: complements.add(z)
assert set(rows)==inventory
for z, verdict in rows.items():
    if verdict!='degenerate': assert (verdict=='complement') == (z in complements), (z,verdict)
print(dict(sorted(counts.items())))
print('Independent inventory and complementary classifications checked:',len(inventory),len(complements))
for x in sys.argv[2:]: print(hashlib.sha256(Path(x).read_bytes()).hexdigest(),x)
assert counts['hit=1']==0,counts
