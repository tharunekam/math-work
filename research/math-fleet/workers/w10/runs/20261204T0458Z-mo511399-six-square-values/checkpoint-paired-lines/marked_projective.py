"""Construct six signed rational square values by two secants; test all four branch poles."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,resource,sys
def rational_sqrt(x):
    if x<0:return None
    y=Q(isqrt(x.numerator),isqrt(x.denominator))
    return y if y*y==x else None
def gcdq(a,b):return Q(gcd(a.numerator,b.numerator),lcm(a.denominator,b.denominator))
def coefficients(u,v,r,sg):
    # (g,h,P,U,marked triple) records. r is 0 or the negative reciprocal of a.
    g,h,P,U,x=u;G,H,PP,V,y=v;assert P==PP
    dg=g-G;dh=h-H
    if r==0:
        if not dh:return None
        C=Q(1,P);inter=1
        m1=-Q(dg,dh)-C*dh/4;m2=-Q(dg,dh)+C*dh/4
    else:
        a=-1/r
        if dh==0:
            if sg<0:return None
            C=a/U;inter=0;m1=Q(1);m2=rational_sqrt(Q(V,U))
            assert m2 is not None
        else:
            inter=1
            if U==V:
                if sg<0:return None
                C=16*U/(a*dh*dh)
            else:
                sgn=sg*Q(isqrt(U*V),V);assert sgn*sgn==Q(U,V)
                C=4*(a*dh+dg)*(sgn-1)/(dh*dh*(sgn+1))
            m1=-Q(dg,dh)-C*dh/4;m2=-Q(dg,dh)+C*dh/4
    if C==0:return None
    F0=inter**2-C*P;A=2*inter*m1+C*h;B=m1*m1-C*g
    assert A==2*inter*m2+C*H and B==m2*m2-C*G
    assert ((C*r+B)*r+A)*r+F0==0
    return F0,A,B,C,m1,m2,inter
def rebase(roots,xs,count):
    found=[]
    for pole in [None,*roots]:
        if pole in xs:continue
        if pole is None:rs=list(roots);zs=list(map(Q,xs))
        else:rs=[Q(0),*[1/(r-pole)for r in roots if r!=pole]];zs=[1/(Q(x)-pole)for x in xs]
        for sign in (1,-1):
            R=[z*sign for z in rs];Z=[z*sign for z in zs];lo,hi=min(R),max(R);count['charts']+=1
            if min(Z)<=hi:continue
            count['exterior']+=1
            g=Z[0]-lo
            for z in Z[1:]:g=gcdq(g,z-lo)
            if g<=hi-lo:continue
            count['gcd_ok']+=1;t=g/(hi-lo);bound=(t.numerator-1)//t.denominator
            if bound>1000000:count['cap_omissions']+=1;continue
            for h in range(1,bound+1):
                count['origins']+=1;o=lo+g/h;ds=[o-r for r in R];d=Q(lcm(*(v.numerator for v in ds)),gcd(*(v.denominator for v in ds)))
                marks=[(z-o)/d for z in Z]
                if any(m<=0 or m.denominator!=1 for m in marks):continue
                abc=sorted(int(d/z)for z in ds);marks=sorted(map(int,marks))
                values=[prod(a*x+1 for a in abc)for x in marks]
                if all(isqrt(k)**2==k for k in values):found.append([abc,marks,list(map(isqrt,values))])
    return found
def test_pair(u,v,r,sg,count,found,examples):
    if set(u[-1])&set(v[-1]):return
    count['eligible_pair_signs']+=1
    t=coefficients(u,v,r,sg)
    if t is None:return
    F0,A,B,C,m,n,k=t;count['constructed_cubics']+=1
    # The residual quadratic after removing X-r.
    G=B+r*C;H=A+r*G;s=rational_sqrt(G*G-4*C*H)
    if not s:return
    rs=[r,(-G+s)/(2*C),(-G-s)/(2*C)]
    if len(set(rs))<3:return
    assert all(((C*x+B)*x+A)*x+F0==0 for x in rs)
    count['full_split']+=1
    xs=(*u[-1],*v[-1])
    for X,mm in [(u[-1],m),(v[-1],n)]:
        for x in X:assert ((C*x+B)*x+A)*x+F0==(mm*x+k)**2
    if len(examples)<3:examples.append({'P':u[2],'original_six':xs,'cubic_coefficients_ascending':list(map(str,(F0,A,B,C))),'roots':list(map(str,rs))})
    found.extend(rebase(rs,xs,count))
def cubic(n,a):
    x,y,z=n;return (a*x+1)*(a*y+1)*(a*z+1)
def main():
    maxP,amax=map(int,sys.argv[1:3]);resource.setrlimit(resource.RLIMIT_CPU,(116,125))
    store=defaultdict(list)
    for x in range(1,maxP):
        if x*(x+1)*(x+2)>maxP:break
        for y in range(x+1,maxP):
            if x*y*(y+1)>maxP:break
            for z in range(y+1,maxP//(x*y)+1):store[x*y*z].append((x,y,z))
    n=amax*maxP//2+2
    sf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if sf[p]!=p:continue
        for i in range(p*p,n+1,p*p):
            while sf[i]%(p*p)==0:sf[i]//=p*p
    count=Counter();found=[];examples=[]
    for P,T in sorted(store.items()):
        if len(T)<2:continue
        for a in range(amax+1):
            r=Q(-1,a) if a else Q(0);items=defaultdict(list)
            for x,y,z in T:
                U=cubic((x,y,z),a) if a else P;sf0=1
                if a:
                    for xx in (x,y,z):
                        v=sf[1+a*xx];g=gcd(sf0,v);sf0=sf0//g*(v//g)
                items[sf0].append((x+y+z,x*y+x*z+y*z,P,U,(x,y,z)))
            for group in items.values():
                for u,v in combinations(group,2):
                    for sg in ([1,-1] if a else [1]):test_pair(u,v,r,sg,count,found,examples)
    summary={'max_marked_product':maxP,'anchoring_reciprocal_a_max':amax,'anchor_zero_included':True,'counts':dict(count),'marked_full_split_examples':examples,'normalized_sixes':found}
    p=Path(__file__).with_name(f'projective-{maxP}-{amax}.json');p.write_text(json.dumps(summary,indent=2)+'\n');print(count,found)
if __name__=='__main__':main()
