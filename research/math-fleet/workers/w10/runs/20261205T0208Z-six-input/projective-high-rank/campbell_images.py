"""Exhaust the full set of rationally split degree-two quotients and doubling images from the seven source models and signed control."""
from sweep import *
from pair_bound import MODELS,model

def packets():
    for i,row in enumerate(MODELS):
        A,B,P,_=model(row)
        doubles=[add(A,B,p,p) for p in P]
        yield i,'double',None,A,B,doubles
        roots=[-A,0,B]
        for e in roots:
            others=[v for v in roots if v!=e];a=2*e-sum(others);b=prod(e-r for r in others)
            if b<=0 or isqrt(b)**2!=b:
                yield i,'nonsplit',e,None,None,None
                continue
            d=isqrt(b);targetRoots=sorted([0,a-2*d,a+2*d]);mid=targetRoots[1]
            A2,B2=mid-targetRoots[0],targetRoots[2]-mid
            scale=1
            from sympy import factorint
            for p,dg in factorint(gcd(A2,B2)).items():scale*=int(p)**(dg//2)
            A2//=scale**2;B2//=scale**2;image=[]
            for x,y in P:
                u=x-e
                X=(u+a+b/u-mid)/scale**2;Y=y*(1-b/u**2)/scale**3
                assert Y**2==X*(X+A2)*(X-B2)
                image.append((X,Y))
            yield i,'split',e,A2,B2,image

if __name__=='__main__':
    for i,kind,e,A,B,P in packets():
        if P is None:result=dict(status='no_full_rational_2torsion')
        elif any(p is None or not p[1] for p in P):result=dict(status='point_maps_to_identity_or_2torsion')
        else:
            result=sweep(A,B,P)
        print(json.dumps(dict(curve=i,map=kind,kernelRoot=e,AB=[A,B],images=P,**result),separators=(',',':'),default=str),flush=True)
