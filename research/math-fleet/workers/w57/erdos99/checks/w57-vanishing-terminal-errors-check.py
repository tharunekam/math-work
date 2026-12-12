from fractions import Fraction as F
from bisect import bisect_left, bisect_right
import random, json, hashlib, sys
from pathlib import Path

def norm2(p): return p[0]*p[0]+p[1]*p[1]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def circle(D):
    # Rational parametrization of a circle, ordered by angle. Select adjacent
    # points greedily, then enforce the wraparound gap. Adjacent separation
    # implies all-pair separation on a circle (shorter angular arc).
    K=2*D
    pts=[]
    for i in range(-4*K,4*K+1):
        q=K*K+i*i
        p=(F(D*(K*K-i*i),q),F(2*D*K*i,q))
        if not pts or norm2(sub(p,pts[-1]))>=1: pts.append(p)
    while len(pts)>1 and norm2(sub(pts[0],pts[-1]))<1: pts.pop()
    assert all(norm2(p)==D*D for p in pts)
    assert all(norm2(sub(pts[i],pts[i-1]))>=1 for i in range(len(pts)))
    return pts

def multiplicity(pts_sorted,xs,t,r,D):
    count=0
    for w in pts_sorted:
        x=w[0]+t[0]; y=w[1]+t[1]
        for z in pts_sorted[bisect_left(xs,x-r):bisect_right(xs,x+r)]:
            if (z[0]-x)**2+(z[1]-y)**2<=r*r and 1<=norm2(sub(z,w))<=D*D:
                count+=1
    return count

rng=random.Random(991260)
cases=above_two=total_points=total_pairs=0
max_count=0
for D in (160,320,640):
    p=circle(D); total_points+=len(p); ps=sorted(p); xs=[a[0] for a in ps]
    for eps in (F(0),F(1,100*D),F(1,128),F(1,32),F(1,16)):
        r=4*eps
        for _ in range(20):
            i=rng.randrange(len(p)); j=(i+rng.choice((1,1,2,3,5,10)))%len(p)
            d=sub(p[j],p[i]); t=(d[0]+r*F(rng.randrange(-4,5),8),d[1]+r*F(rng.randrange(-4,5),8))
            if not F(9,16)<=norm2(t)<=D*D: continue
            c=multiplicity(ps,xs,t,r,D); cases+=1; total_pairs+=c; max_count=max(max_count,c)
            if c>2:
                above_two+=1
                # Multiplicity bound 2+80 D eps/|t|, squared to avoid roots.
                assert (c-2)**2*norm2(t)<=(80*D*eps)**2,(D,eps,t,c)
# Independent shell count: exact rational translated square lattice, which
# meets the separation hypothesis even though not triangular.
shell_cases=0
for L in range(2,22):
    for _ in range(20):
        u,v=F(rng.randrange(16),16),F(rng.randrange(16),16)
        count=0; weighted=F(0)
        for a in range(-L-2,L+3):
            for b in range(-L-2,L+3):
                q=norm2((a+u,b+v))
                if q<=(L+F(1,4))**2:
                    count+=1
                    if q>=F(9,16):
                        j=0
                        while (j+1)**2<=q: j+=1
                        weighted+=F(4,3) if j==0 else F(1,j)
        assert count<=16*L*L
        assert weighted<=64*L # upper bound on reciprocal sum, no irrational evaluation
        shell_cases+=1
print(json.dumps({'python':sys.version.split()[0],'seed':991260,'circle_points':total_points,'multiplicity_cases':cases,'cases_above_two':above_two,'maximum_multiplicity':max_count,'pairs_counted':total_pairs,'translated_lattice_shell_cases':shell_cases,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'exit':0},indent=2))
