from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import json
N=2187
def coords(a):return tuple(a//3**i%3 for i in range(7))
def encode(v):return sum(a*3**i for i,a in enumerate(v))
D=[coords(i) for i in range(N)]
opp=[encode(tuple(-a%3 for a in v)) for v in D]
def norm(v):return min(v,opp[v])
@lru_cache(None)
def add(x,y):return encode(tuple((a+b)%3 for a,b in zip(D[x],D[y])))
def span(coords):
    V={0}
    for x in coords:V|={add(v,k) for v in V for k in (x,opp[x])}
    return sorted({norm(v) for v in V if v})
def line(x,y):return (norm(add(x,y)),norm(add(x,opp[y])))
q=json.loads(Path("petersen-light-matchings.json").read_text())
I=q["orbits"][3]["indices"];blocks=[list(h) for h in q["vertices"]]
for j,i in enumerate(I):
    for b in q["edges"][i]:blocks[b].append(5+j)
for b in blocks:
    if len(b)==3:b.append(14)
assert all(len(b)==4 for b in blocks)
def physical(xx):
    S=set(xx)
    if len(S)!=len(xx) or 0 in S:return None
    for a,b in combinations(xx,2):
        if S.intersection(line(a,b)):return None
    occupied={}; pairs=set()
    for j,b in enumerate(blocks):
        rays={xx[i] for i in b};P=set(span(rays))
        if len(P)!=13 or P&S!=rays:return None
        for z in P-rays:
            if z in occupied:return None
            occupied[z]=j
        pairs.update(tuple(sorted((i,i2))) for i,i2 in combinations(b,2))
    for i in range(5):
        for j in range(5,len(xx)):
            if (i,j) not in pairs:
                for ray in line(xx[i],xx[j]):
                    if ray in occupied and occupied[ray]!=10+i:return None
                    occupied[ray]=10+i
    return occupied
def project(xx,ker):
    i=next(j for j,z in enumerate(D[ker]) if z)
    return [norm(encode(tuple((a-u*D[x][i]*D[ker][i])%3 for a,u in zip(D[x],D[ker])))) for x in xx]
rows=[list(map(int,r.split()[2:])) for r in Path("all-quotient-286.log").read_text().splitlines() if r.startswith("quotient")]
result=[]
for X in rows:
    V=span(X); S=set(X); occupied=physical(X);assert occupied and len(V)==364
    p0=p1=p2=0;good=[]
    for z in V:
        if z in S or z in occupied:continue
        p0+=1
        if any(z in line(a,b) for a,b in combinations(S,2)):continue
        p1+=1
        if any(set(line(z,a))&occupied.keys() for a in S):continue
        p2+=1;good.append(z)
    images=[]
    for h in V:
        yy=project(X,h)
        if physical(yy):images.append([h,yy])
    result.append(dict(X=X,locally_allowed_pivots=good,pivot_audit=[p0,p1,p2],admissible_rank_5=images))
print([(r["pivot_audit"],len(r["admissible_rank_5"])) for r in result])
Path("four-rank6-pivot-286.json").write_text(json.dumps({"blocks":blocks,"results":result})+"\n")
