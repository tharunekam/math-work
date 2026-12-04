"""Numerical discovery screen on finite algebraic list for three regular m-gons.
A near candidate is never a proof; surviving configurations require exact
reconstruction, checking all squared distances and checking determinants.
"""
import argparse
import json
import math
from itertools import combinations_with_replacement, product
import numpy as np

def unique_count(v,eps=5e-8):
    a=np.sort(np.array(v).ravel())
    return 1+int(np.count_nonzero(np.diff(a)>eps))
def sparse_pairs(m):
    theta=2*math.pi/m
    h=m//2
    limit=m+h-1
    A=2-2*np.cos(theta*np.arange(1,h+1))
    Ccos=np.cos(theta*np.arange(m))
    Csin=np.sin(theta*np.arange(m))
    seen=set()
    survivors=[]
    stats={'raw_candidates':0,'generic_pairs_tested':0}
    def test(x,y,s):
        stats['raw_candidates']+=1
        if not (1e-10<s<1-1e-10):
            return
        r=math.sqrt(s)
        angle=abs(math.remainder(math.atan2(y,x),theta))
        if min(angle,theta/2-angle)<1e-8:
            return
        key=(round(s,9),round(angle,9))
        if key in seen:
            return
        seen.add(key)
        stats['generic_pairs_tested']+=1
        val=np.r_[A,s*A,1+s-2*r*np.cos(angle+theta*np.arange(m))]
        sz=unique_count(val)
        if sz<=limit:
            survivors.append({'r':r,'angle':angle,'count':sz})
    # Any generic cross distance collision with the intra-ring sets supplies,
    # after cyclic relabeling, x = u + v*s. Here s=r^2, x+iy=r*exp(i*phase).
    # Enumerate its A and B (s*A) forms.
    constraints=[((1-a)/2,.5) for a in A]+[(.5,(1-b)/2) for b in A]
    # Case I: an A vs s*A collision fixes s. At least one additional C overlap
    # is required since max(|A|,|sA|) + |C| already meets the target.
    for i in range(h):
        for j in range(i+1,h):
            s=A[i]/A[j]
            for u,v in constraints:
                x=u+v*s
                y2=s-x*x
                if y2>=-1e-11:
                    test(x,math.sqrt(max(0,y2)),s)
    # Case II: no A-s*A collisions. At least h+1 different cross distances
    # must coincide with intra-ring distances. Pick two non-antipodal slots.
    # Normalizing the first as C_0, the second as C_d fixes y=w+z*s.
    # The Euclidean constraint x^2+y^2=s is quadratic.
    for d in range(1,(m+1)//2):
        cd=Ccos[d]
        sd=Csin[d]
        for u,v in constraints:
            for U,V in constraints:
                w=(u*cd-U)/sd
                z=(v*cd-V)/sd
                a=v*v+z*z
                b=2*(u*v+w*z)-1
                c=u*u+w*w
                if a<1e-14:
                    if abs(b)>1e-12:
                        s=-c/b
                        test(u+v*s,w+z*s,s)
                    continue
                disc=b*b-4*a*c
                if disc < -1e-12:
                    continue
                root=math.sqrt(max(0,disc))
                # Stable quadratic evaluation, avoiding cancellation.
                q=-.5*(b+math.copysign(root,b))
                for s in ((q/a,c/q) if abs(q)>1e-14 else (-b/(2*a),)):
                    test(u+v*s,w+z*s,s)
    return sorted(survivors,key=lambda p:(p['r'],p['angle'])),stats

def check_triples(m,sparse):
    theta=2*math.pi/m
    dirs=np.exp(1j*theta*np.arange(m))
    # In an admissible triple at least two of its three pairs of polygons
    # have generic angle offset. Those pairs share a polygon, normalized here.
    # Allow either relative radius, and both signs of the offset.
    choices=[r*np.exp(sig*1j*p['angle']) for p in sparse for
        r in (p['r'],1/p['r']) for sig in (1,-1)]
    candidates=[]
    best=None
    for a,b in combinations_with_replacement(choices,2):
        verts=np.r_[dirs,a*dirs,b*dirs]
        X=np.sort(np.unique(np.round(verts,8)))
        if len(X)<3*m:
            continue
        # In each of six orbits select all distances from a single vertex.
        D=np.r_[abs(dirs[1:]-1)**2,abs(a*(dirs[1:]-1))**2,
            abs(b*(dirs[1:]-1))**2,abs(a*dirs-1)**2,
            abs(b*dirs-1)**2,abs(b*dirs-a)**2]
        count=unique_count(D)
        if best is None or count<best:
            best=count
        if count<(3*m)//2:
            candidates.append((a.real,a.imag,b.real,b.imag,count))
    return best,candidates

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-order',type=int,default=32)
    args=ap.parse_args()
    for m in range(6,args.max_order+1):
        ps,stats=sparse_pairs(m)
        best,C=check_triples(m,ps)
        print(json.dumps({'m':m,**stats,'sparse_generic_pairs':ps,
            'best_three':best,'candidate_triples':C}),flush=True)
