"""Outward-rounded certified real-root boxes for the symmetric diameter heptagon.

Reject a box only when one mandatory equality, diameter inequality or strict
hull orientation is contradicted throughout. Small residual intervals around
zero are kept. Cluster sizes summarize interval separation of the pin hues.
"""
from flint import arb,acb,fmpz_poly,ctx
from itertools import combinations
import json,sys
ctx.prec=192
z=acb(0,2*arb.pi()/5).exp()
u=z*z
v=z**4
L=2-u.real*2
DIAM={(0,3),(0,4),(1,4),(1,5),(2,5),(2,6),(3,6)}
def sq(a,b):
    d=a-b
    return d.real*d.real+d.imag*d.imag
def orient(a,b,c):
    x=b-a;y=c-a
    return x.real*y.imag-x.imag*y.real
def cluster(values):
    vals=sorted(values,key=lambda h:float(h.mid()))
    out=[]
    for a in vals:
        if out and out[-1].overlaps(a):out[-1]=out[-1].union(a)
        else:out.append(a)
    return out
def candidate_frames(f):
    F=fmpz_poly(f);neg=0
    for j,(t,k) in enumerate(F.complex_roots()):
        assert k==1
        if not (sq(t,acb(0))-L).contains(0):continue
        P=u+t
        rad=L-P.imag*P.imag
        if rad<0:continue
        delta=rad.sqrt() if rad>0 else arb(0).union(abs(rad).sqrt())
        for sign in (-1,1):
            b=acb(P.real+sign*delta)
            sites=[u,b,u.conjugate(),v,P,P.conjugate(),v.conjugate()]
            edges=[(i,j,sq(sites[i],sites[j])) for i,j in combinations(range(7),2)]
            if any(Q>L for i,j,Q in edges) or any(orient(*q)<0 for q in combinations(sites,3)):continue
            hues=cluster([Q for i,j,Q in edges])
            yield j,sign,sites,hues,edges
def census(data):
    result=[]
    for f in data['potential_palette_collisions']:
        rows=[]
        for j,s,sites,h,edges in candidate_frames(f):
            uncertain_zero=any(d.contains(0) for i,k,d in edges)
            uncertain_orient=sum(orient(*q).contains(0) for q in combinations(sites,3))
            extra_diameter=sum((d-L).contains(0) for i,k,d in edges if (i,k) not in DIAM)
            rows.append(dict(index=j,side=s,hues=len(h),potential_coincidence=uncertain_zero,
                undetermined_orientation=uncertain_orient,undetermined_extra_diameters=extra_diameter))
        result.append(dict(f=f,frames=rows))
    return result
if __name__=='__main__':print(json.dumps(census(json.load(open(sys.argv[1]))),separators=(',',':')))
