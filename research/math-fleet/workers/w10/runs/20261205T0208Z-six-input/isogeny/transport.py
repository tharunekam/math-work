"""Vélu transport of new split quotients and an exact bounded search for positive integer input normalizations."""
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from pathlib import Path
from itertools import product
import hashlib,json
import sympy as S
from gcd_cliques import compute
here=Path(__file__).resolve().parent
src=here/'../signature/coeff-24000-anchors-12/input-marks.tsv'

def transport(a,b,c,marks,e,Bh,A,minimum=6):
    ABC=a*b*c
    r=[Q(0),Q(A-2*Bh),Q(A+2*Bh)]
    f=lambda x:prod(x-y for y in r)
    A2=-sum(r);B2=r[1]*r[2]
    def add(P,Q_):
        if P is None:return Q_
        if Q_ is None:return P
        u,v=P;w,y=Q_
        if u==w and v==-y:return None
        m=(3*u*u+2*A2*u+B2)/(2*v) if u==w else (v-y)/(u-w)
        z=m*m-A2-u-w
        return (z,-v+m*(u-z))
    tors=[None,*[(j,Q(0)) for j in r]]
    def orbit(P):return {z[0] for t in tors if (z:=add(P,t)) is not None}
    ims=[];imdesc=[]
    for x in [0,*sorted(marks)]:
        ff=prod(1+k*x for k in (a,b,c));y=isqrt(ff);assert y*y==ff
        u=Q(ABC*x-e);v=Q(ABC*y)
        img=(u+A+Bh*Bh/u,v*(1-Bh*Bh/(u*u)))
        assert img[1]**2==f(img[0])
        ims.append(img);imdesc.append([x,str(img[0]),str(img[1])])
    def ball(generators,rad):
        powers=[]
        for p in generators:
            seq=[None]
            for _ in range(rad):seq.append(add(seq[-1],p))
            powers.append({i:(seq[i] if i>=0 else (seq[-i][0],-seq[-i][1]) if seq[-i] else None) for i in range(-rad,rad+1)})
        ans=set()
        def walk(i,remain,pt,signchosen):
            if i==len(generators):
                ans.update(orbit(pt));return
            for j in range(-remain if signchosen else 0,remain+1):
                walk(i+1,remain-abs(j),add(pt,powers[i][j]),signchosen or j!=0)
        walk(0,rad,None,False);return ans
    base=ball(ims,4)
    direct={}
    for den in range(1,5):
        for root in r:
            where=int(root)*den*den
            for n in range(where-1024,where+1025):
                if gcd(n,den)!=1:continue
                val=prod(n-int(z)*den*den for z in r)
                if val<0:continue
                y=isqrt(val)
                if y*y==val:
                    pt=(Q(n,den*den),Q(y,den**3));assert f(pt[0])==pt[1]**2
                    direct[pt[0]]=pt
    fresh=[];of=set(base)
    for x,p in sorted(direct.items(),key=lambda z:(max(abs(z[0].numerator),z[0].denominator),z[0])):
        if x in of:continue
        of.update(orbit(p))
        if len(fresh)<3:fresh.append(p)
    pts=base|of|(ball(ims+fresh,3) if fresh else set())
    ans=compute([],pts,roots=r,minimum=minimum)['charts']
    assert all(not u['unsearched_large'] for u in ans)
    hits=[z for u in ans for z in u['found']]
    for z in hits:
        assert len(z['x'])>=minimum and all(isqrt(prod(1+a*x for a in z['coeffs']))**2==prod(1+a*x for a in z['coeffs']) for x in z['x'])
    return dict(source=[a,b,c],kernel=e,roots=list(map(int,r)),source_image=imdesc,distinct_images=len(set(p[0] for p in ims)),
                direct_points=len(direct),direct_outside_base=len(set(direct)-base),fresh_generators=[list(map(str,p)) for p in fresh],
                base_points=len(base),pool_points=len(pts),pool_sha256=hashlib.sha256('\n'.join(map(str,sorted(pts))).encode()).hexdigest(),
                pair_edges=[d['edges'] for d in ans],searched_cliques=[d['nodes'][minimum] for d in ans],hits=hits)

def main():
    curves={}
    for line in src.read_text().splitlines():
        a,b,c,*xs=map(int,line.split()); g=gcd(a,gcd(b,c))
        curves.setdefault((a//g,b//g,c//g),set()).update(g*v for v in xs)
    res=[];pre=[]
    for (a,b,c),marks in curves.items():
        es=[-b*c,-a*c,-a*b]
        for e in [es[0],es[-1]]:
            zz=[v-e for v in es if v!=e];B=prod(zz);h=isqrt(B)
            if h*h!=B:continue
            A=-sum(zz);R,S_=A-2*h,A+2*h
            jj=Q(256*(R*R-R*S_+S_*S_)**3,R*R*S_*S_*(R-S_)**2)
            bound=prod(p for p in S.factorint(jj.denominator) if p!=2)
            old=(a,b,c) in [(1,280,1121),(3,10,253)]
            sel=not old and bound>500000
            pre.append(dict(abc=[a,b,c],marks=sorted(marks),kernel=e,j=str(jj),odd_bad_product=int(bound),old=old,selected=bool(sel)))
            if sel:res.append(transport(a,b,c,marks,e,h,A))
    return dict(input_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),primitive_sources=len(curves),split_roots=pre,results=res)
if __name__=='__main__':print(json.dumps(main(),separators=(',',':')))
