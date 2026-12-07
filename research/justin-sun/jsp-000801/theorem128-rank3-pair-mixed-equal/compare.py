import re,sys,collections,hashlib,math
from pathlib import Path
from itertools import product
P,K=map(int,sys.argv[1:3]); assert (P==1 and K in (2,4,6,8,10,12)) or (P==3 and K in (2,4,8,10))
a,b=(Path(x).read_text().splitlines() for x in sys.argv[3:])
clean=lambda l: re.sub(r' nodes=\d+','',l)
assert len(a)==len(b)
assert [clean(l) for l in a]==[clean(l) for l in b]
rows={tuple(map(int,l.split()[:4])):l.split()[-1] for l in a}
assert len(rows)==len(a)
counts=collections.Counter(rows.values())
assert set(counts)<= ({'degenerate','complement','covered','graph=excluded','hit=0','hit=1'} | {f'covered{k}' for k in range(1,12,2)} | {f'covered13-{k}' for k in range(2,13,2)} | {f'covered23-{k}' for k in range(1,12,2)}),counts
# Independent inverse lift, bounded directly by the coordinate image of the short box.
inventory=set(); complements=set()
for p,q,r,s in product(range(12*P+3*K+1),range(-6*P,6*P+1),range(3*P+1),range(3*P+1)):
    z=(p,q,r,s)
    if r>s or math.gcd(*z)!=1 or next(x for x in z if x)<0 or sum(z)%2: continue
    # Bound the multiplier using a nonzero coordinate. Exact inverse lift:
    # g*z=(P*t-K*u,P*(v-u),P*w,P*h).
    gmax=min(m//abs(x) for x,m in zip(z,(12*P+3*K,6*P,3*P,3*P)) if x)
    for g in range(1,gmax+1):
        if g*r%P or g*s%P: continue
        for u in range(-3,4):
            t=g*p+K*u; v=g*q+P*u
            if t%P==0 and v%P==0 and abs(t)<=12*P and abs(v)<=3*P:
                inventory.add(z)
                if t==0: complements.add(z)
assert set(rows)==inventory
for z, verdict in rows.items():
    if verdict!='degenerate': assert (verdict=='complement') == (z in complements), (z,verdict)
print(dict(sorted(counts.items())))
print('Independent inventory and complementary classifications checked:',len(inventory),len(complements))
for x in sys.argv[3:]: print(hashlib.sha256(Path(x).read_bytes()).hexdigest(),x)
assert counts['hit=1']==0,counts
