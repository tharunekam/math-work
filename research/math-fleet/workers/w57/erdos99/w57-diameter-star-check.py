import hashlib, itertools, json, platform, random
from fractions import Fraction as F
from pathlib import Path
rng=random.Random(991259)

def sub(p,q): return p[0]-q[0],p[1]-q[1]
def neg(p): return -p[0],-p[1]
def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def Q(p): return p[0]*p[0]+p[0]*p[1]+p[1]*p[1]
def dot2(p,q): return 2*p[0]*q[0]+p[0]*q[1]+p[1]*q[0]+2*p[1]*q[1]
def inside(u,v,w):
    if cross(u,v)<0: u,v=v,u
    assert cross(u,v)>0
    return any(cross(u,z)>=0 and cross(z,v)>=0 for z in (w,neg(w)))

def test_configuration(ps):
    ds={(i,j):Q(sub(ps[i],ps[j])) for i,j in itertools.combinations(range(len(ps)),2)}
    assert min(ds.values())>=1
    D2=max(ds.values()); es=[e for e,d in ds.items() if d==D2]
    P=[sub(ps[i],ps[j]) for i,j in es for i,j in ((i,j),(j,i))]
    assert all(Q(sub(p,q))>=1 for p,q in itertools.combinations(P,2))
    nbs={i:[] for i in range(len(ps))}
    for i,j in es: nbs[i].append(j);nbs[j].append(i)
    tests=0
    for x,ns in nbs.items():
        for y,z in itertools.combinations(ns,2):
            u,v=sub(ps[y],ps[x]),sub(ps[z],ps[x]); assert dot2(u,v)>=D2
            for a,b in es:
                if x not in (a,b):
                    assert not inside(u,v,sub(ps[b],ps[a]))
                    tests+=1
    return len(es),tests,sum(len(ns)>=2 for ns in nbs.values())

configurations=edges=tests=stars=0
for _ in range(500):
    ps=rng.sample([(a,b) for a in range(-4,5) for b in range(-4,5)],rng.randint(4,25))
    k,t,s=test_configuration(ps); configurations+=1; edges+=k; tests+=t; stars+=s
# Rational samples of all three Reuleaux arcs, with exact diameter and many stars.
for m in range(3,16):
    D=10000; ps={(F(0),F(0)),(F(D),F(0)),(F(0),F(D))}
    for j in range(1,m):
        t=F(1)+F(j,m); x=(2-t)/(1-t+t*t); p=(D*(1-x),D*t*x)
        for _ in range(3): ps.add(p);p=(D-p[0]-p[1],p[0])
    ps=sorted(ps)
    k,t,s=test_configuration(ps)
    assert k==3*m and s==3
    configurations+=1; edges+=k; tests+=t; stars+=s

# Independent robust inverse multiplicity checks on separated rational Euclidean circle sets.
def norm2(p): return p[0]*p[0]+p[1]*p[1]
robust_cases=robust_pair_tests=max_multiplicity=0
for _ in range(45):
    D=rng.randint(160,1000); e=F(1,100*D); r=4*e
    P=[]
    for j in rng.sample(range(-1000,1001),100):
        t=F(j,1000); p=(D*(1-t*t)/(1+t*t),2*D*t/(1+t*t))
        if all(norm2(sub(q,z))>=1 for q in (p,neg(p)) for z in P):
            P.extend([p,neg(p)])
        if len(P)>=32: break
    assert all(norm2(p)==D*D for p in P)
    ds=[sub(z,w) for w,z in itertools.permutations(P,2) if 1<=norm2(sub(z,w))<=D*D]
    if not ds: continue
    for d in rng.sample(ds,min(25,len(ds))):
        t=(d[0]+rng.randint(-3,3)*e,d[1])
        if norm2(t)>D*D: continue
        mult=sum(norm2(sub(v,t))<=r*r for v in ds)
        assert 1<=mult<=2
        robust_cases+=1; robust_pair_tests+=len(ds); max_multiplicity=max(max_multiplicity,mult)
# Exact scalar bounds at the worst allowed error, conservative constants in the note.
for D in [160,161,200,500,1000,10**6]:
    e=F(1,100*D)
    assert (4*D+1)*4*e<F(17,100)
    assert 2*F(2201,1000)**2+F(22,7)<14
    assert 1+2*3**4+7<=170
print(json.dumps({'python':platform.python_version(),'seed':991259,'geometric_configurations':configurations,'diameter_edges':edges,'multi_neighbor_stars':stars,'angular_block_tests':tests,'rational_reuleaux_families':13,'robust_increment_cases':robust_cases,'robust_ordered_pair_tests':robust_pair_tests,'max_multiplicity':max_multiplicity,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'exit':0,'scope':'exact finite geometric and arithmetic regression, not optimizer search or Lean verification'},indent=2))
