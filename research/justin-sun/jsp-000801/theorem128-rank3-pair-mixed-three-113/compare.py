import re,sys,collections,hashlib,math
from pathlib import Path
from itertools import product
K=int(sys.argv[1]); assert K in (1,3,5,7,9,11)
a,b=(Path(x).read_text().splitlines() for x in sys.argv[2:])
clean=lambda l: re.sub(r' nodes=\d+','',l)
assert [clean(l) for l in a]==[clean(l) for l in b]
rows={tuple(map(int,l.split()[:4])):l.split()[-1] for l in a}
assert len(rows)==len(a)
counts=collections.Counter(rows.values())
assert set(counts)<= ({'degenerate','complement','covered','coveredEqual','covered111','covered112','graph=excluded','hit=0','hit=1'} | {f'covered{k}' for k in range(1,12,2)} | {f'covered13-{k}' for k in range(2,13,2)} | {f'covered23-{k}' for k in range(1,12,2)}),counts
inventory=set(); complements=set()
bounds=(12+3*K,6,12,3)
for z in product(range(bounds[0]+1),range(-6,7),range(-12,13),range(4)):
    if math.gcd(*z)!=1 or next(x for x in z if x)<0 or sum(z)%2: continue
    gmax=min(m//abs(x) for x,m in zip(z,bounds) if x)
    for g in range(1,gmax+1):
        for u in range(-3,4):
            t=g*z[0]+K*u; v=g*z[1]+u; w=g*z[2]+3*u
            if abs(t)<=12 and abs(v)<=3 and abs(w)<=3:
                inventory.add(z)
                if t==0: complements.add(z)
assert set(rows)==inventory,(len(rows),len(inventory))
for z,verdict in rows.items():
    if verdict!='degenerate': assert (verdict=='complement')==(z in complements),(z,verdict)
print(dict(sorted(counts.items())))
print('Independent inventory and complementary classifications checked:',len(inventory),len(complements))
for x in sys.argv[2:]: print(hashlib.sha256(Path(x).read_bytes()).hexdigest(),x)
assert counts['hit=1']==0,counts
