import re,sys,collections,hashlib,math
from pathlib import Path
from itertools import product
a,b=(Path(x).read_text().splitlines() for x in sys.argv[1:])
clean=lambda l: re.sub(r' nodes=\d+','',l)
assert len(a)==len(b)==1168
assert [clean(l) for l in a]==[clean(l) for l in b]
rows={tuple(map(int,l.split()[:4])):l.split()[-1] for l in a}
assert len(rows)==1168
counts=collections.Counter(rows.values())
assert set(counts)<= {'degenerate','complement','covered','covered112','graph=excluded','hit=0','hit=1'},counts
# Independent inverse lift, bounded directly by the coordinate image of the short box.
inventory=set(); complements=set()
for p,q,r,s in product(range(22),range(-9,10),range(4),range(4)):
    z=(p,q,r,s)
    if r>s or math.gcd(*z)!=1 or next(x for x in z if x)<0 or sum(z)%2: continue
    for k in range(1,22):
        if k*s>3: break
        for u in range(-3,4):
            t=k*p+3*u; v=k*q+2*u
            if abs(t)<=12 and abs(v)<=3:
                inventory.add(z)
                if t==0: complements.add(z)
assert set(rows)==inventory and len(complements)==104
for z, verdict in rows.items():
    if verdict!='degenerate': assert (verdict=='complement') == (z in complements), (z,verdict)
print(dict(sorted(counts.items())))
print('Independent inventory and complementary classifications checked:',len(inventory),len(complements))
for x in sys.argv[1:]: print(hashlib.sha256(Path(x).read_bytes()).hexdigest(),x)
assert counts['hit=1']==0,counts
