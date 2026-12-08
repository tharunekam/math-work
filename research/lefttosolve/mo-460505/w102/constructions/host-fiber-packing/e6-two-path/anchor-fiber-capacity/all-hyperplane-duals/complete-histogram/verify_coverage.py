"""Independent complete domain coverage audit; exact projective arithmetic."""
import pathlib,json
base=pathlib.Path('.')
a={};b={}
for pattern,z in [('cert-*.json',a),('branch-*.json',b)]:
 for f in base.glob(pattern):
  j=json.load(open(f));k=(j['row'],j['p']);assert k not in z;z[k]=f
assert not a.keys()&b.keys()
N=3**7;pw=[3**i for i in range(7)];d=[tuple(x//v%3 for v in pw) for x in range(N)]
def norm(v):
 if not any(v):return 0
 s=next(x for x in v if x);return sum((s*x%3)*p for x,p in zip(v,pw))
P=[i for i in range(1,N) if norm(d[i])==i];A={1,3,9,27,81}
from functools import lru_cache
from itertools import product,combinations
@lru_cache(None)
def sec(x,y):return {norm([(u+s*v)%3 for u,v in zip(d[x],d[y])]) for s in (1,2)}
@lru_cache(None)
def E(x):return set().union(*(sec(a,x) for a in A-{x}))
def plane(s):return {norm([sum(c*d[x][i] for c,x in zip(co,s[:3]))%3 for i in range(7)]) for co in product(range(3),repeat=3)}-{0}
allk=set();records=[]
for r,(L,Y,K,rosters) in enumerate(json.load(open('four-classes.json'))):
 K=set(K);hosts=[(plane(s),set(s)) for s in rosters];U=set().union(*(h for h,s in hosts));F=set().union(*(E(x) for x in K),*(h-s for h,s in hosts));C=set().union(*(sec(x,y) for x,y in combinations(K,2)))
 pp={p for p in P if p not in K|U|C and not set().union(*(sec(p,x) for x in K))&(F|U)}
 actual={(r,p) for p in pp};allk|=actual;assert actual=={k for k in a.keys()|b.keys() if k[0]==r};records.append((r,len(pp),sum(k in a for k in actual),sum(k in b for k in actual)))
assert allk==a.keys()|b.keys() and len(allk)==954
for record in records:print(*record)
print('TOTAL',len(allk),len(a),len(b))
