"""One HPZ mark after any four branch charts; follow every resulting primitive model independently."""
from sweep import *
from single_anchor import models_at
from hpz_points import roots
from pair_bound import add
sys.path.insert(0,str(DIR.parent/'signature/prerequisites'))
from follow import search
source=json.loads((DIR/'hpz-expanded.json').read_bytes())
A,B=583680,18207
points=[((Q(x)-1696419)/9,Q(y)/27) for x,y in source['fullPoints'] if int(y)]
tor=[None,(Q(-A),Q(0)),(Q(0),Q(0)),(Q(B),Q(0))]
pool={P[0] for p in points for T in tor if (P:=add(A,B,p,T)) is not None}
pool=sorted(pool)
allused=0;out={}
for X in pool:
    rs,used=models_at(A,B,X);allused+=used
    for r in rs:out.setdefault(tuple(r['abc']),[]).append(r)
cf=[]
for abc,known in sorted(out.items()):
    z=search(abc,10**120,20000)
    if z['status']=='completed':
        h={t for t,y in z['marks']}
        assert all(p['t'] in h for p in known)
    cf.append(z)
print(json.dumps(dict(source=len(points),torPool=len(pool),eligible=allused,normalizations=list(out.values()),fullCF=cf),default=str,separators=(',',':')))
