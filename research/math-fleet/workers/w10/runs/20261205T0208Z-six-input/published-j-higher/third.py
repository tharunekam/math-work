"""Third multiple: global translated slots and unshifted rational-approximation search."""
import gzip,json,sys
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from pathlib import Path
from fourth import HERE,PREV,plus
sys.path.insert(0,str(PREV))
from origins import corpus


def shifted():
    count=0;hits=[]
    for r,models in json.loads((PREV/'coprime.json').read_bytes()).items():
        for row in models:
            a,b,c=row['abc'];k=a*b*c;h=a*b+a*c+b*c;S=a+b+c;delta=S*S-4*h
            R=Q(0),Q(k);P=plus(plus(R,R,h,k*S),R,h,k*S)
            x=None if not delta else Q(8*(S*delta+8*k),delta**2)
            assert (P[0]/k if P is not None else None)==x
            for z in (a,b,c):
                u,v=[e for e in (a,b,c) if e!=z]
                point=plus(P,(Q(-u*v),Q(0)),h,k*S)
                y=(Q(-1,z) if x is None else
                   None if 1+z*x==0 else (z-u-v-u*v*x)/(u*v*(1+z*x)))
                assert (point[0]/k if point is not None else None)==y
                count+=1
                if y is not None and y>0 and y.denominator==1:
                    mark=int(y);F=prod(1+e*mark for e in (a,b,c));Y=isqrt(F);assert Y*Y==F
                    hits.append(dict(abc=[a,b,c],z=z,mark=mark,ordinate=Y))
    return dict(global_translated_slots=count,hits=hits)


def F(p,q):
    return Q(p**3*(p+2*q),q**3*(2*p+q))


def uniform_bound(B,C):
    # For R>=100, pre-bound q=S/R by F(q)>=q for q>=1.
    k=Q(C,C-B)
    ratio=Q(1,10000)
    qcap=k*(1+Q(1216,100)*ratio)/(1-6*ratio)
    error=(6*qcap+Q(1216,100)*k)*ratio
    # Tight rational bounds for q and xi from F(q) in [k-error,k+error].
    def lower_root(y):
        lo=0;hi=100
        while F(hi,100)<y:hi*=2
        while hi-lo>1:
            m=(lo+hi)//2
            if F(m,100)<=y:lo=m
            else:hi=m
        return Q(lo,100)
    l=max(Q(1),lower_root(k-error));u=lower_root(k+error)+Q(1,100)
    deriv=6*l*l*(l+1)**2/(2*l+1)**2
    val=(6*u+Q(1216,100)*k)/deriv
    return -(-val.numerator//val.denominator),str(l),str(u)


def convergents(B,C,limit):
    D=C-B
    # Integer polynomial comparison for z>=1.
    def cmp(p,q):
        return D*p**3*(p+2*q)-C*q**3*(2*p+q)
    q=10**(2*len(str(limit))+30);lo=q;hi=2*q
    while cmp(hi,q)<0:hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if cmp(mid,q)<0:lo=mid
        else:hi=mid
    assert cmp(lo,q)<0<cmp(hi,q)
    a,b=lo,q;c,d=hi,q
    p0,p1,q0,q1=0,1,1,0
    while True:
        e,r=divmod(a,b);e1,r1=divmod(c,d)
        assert e==e1 and r and r1
        p2=e*p1+p0;q2=e*q1+q0
        yield p2,q2,p1,q1
        if q2>2*limit:break
        p0,p1,q0,q1=p1,p2,q1,q2
        a,b,c,d=b,r,d,r1


def rational_candidates(B,C,Rmax,K):
    yield_from=set()
    for p,q,p0,q0 in convergents(B,C,Rmax):
        if q<=Rmax:yield_from.add((p,q))
        for v in range(-2*K-1,2*K+2):
            if not v:continue
            abs_v=abs(v)
            maxQ=min(Rmax,max(q,2*K*q//(2*abs_v-1)))
            start=(-v*q0)//q+1;last=(maxQ-v*q0)//q
            for u in range(start,last+1):
                if gcd(u,v)!=1:continue
                P=u*p+v*p0;Q0=u*q+v*q0
                if P<=Q0:continue
                # Necessary centered form bound for at least one scaling g>=1.
                H4=(C-B)*P**3*(P+2*Q0)-C*Q0**3*(2*P+Q0)
                H2=12*(-(C-B)*P*P+2*B*P*Q0+C*Q0*Q0)
                H1=16*((2*B-C)*Q0+(B+C)*P)
                if abs(H4)<=abs(H2)+abs(H1):yield_from.add((P,Q0))
    yield from sorted(yield_from,key=lambda p:(p[1],p[0]))


def scales(H4,H2,H1,upper):
    assert H4
    if H4<0:H4,H2,H1=-H4,-H2,-H1
    maxg=min(upper,isqrt((abs(H2)+abs(H1))//H4))
    # The positive half-line has at most one derivative zero.
    critical=isqrt(max(0,(-H2)//(3*H4)))
    cuts=sorted(set(t for t in (1,critical,critical+1,maxg) if 1<=t<=maxg))
    def eq(g):return H4*g**3+H2*g+H1
    found=set(t for t in cuts if not eq(t))
    for lo,hi in zip(cuts,cuts[1:]):
        q=eq(lo)
        if q*eq(hi)>=0:continue
        while hi-lo>1:
            m=(lo+hi)//2;v=eq(m)
            if v==0:found.add(m);break
            if v*q>0:lo=m
            else:hi=m
    return found


def point(r,s,e,B,C):
    t=r+s+e
    assert 2<=r<s<t
    G=[r*r-1,s*s-1,t*t-1];x=gcd(*G);a,b,c=[v//x for v in G]
    assert Q(c*(b-a),b*(c-a))==Q(B,C)
    h=a*b+a*c+b*c;d=a*b*c;S=a+b+c;delta=S*S-4*h
    assert delta and Q(8*(S*delta+8*d),delta**2)==x
    R=(Q(0),Q(d));P=plus(plus(R,R,h,d*S),R,h,d*S)
    assert P[0]==d*x and (P[1]/d)**2==(r*s*t)**2==prod(1+v*x for v in (a,b,c))
    return dict(abc=[a,b,c],mark=x,ordinate=r*s*t,roots=[r,s,t],sign=e)


def direct(B,C,last):
    hits=[]
    for r in range(2,last+1):
        for e in (-1,1):
            def sign(s):
                t=r+s+e
                return C*(t*t-1)*(s*s-r*r)-B*(s*s-1)*(t*t-r*r)
            lo=r;hi=2*r
            while sign(hi)<0:hi*=2
            while hi-lo>1:
                m=(hi+lo)//2
                if sign(m)<0:lo=m
                else:hi=m
            if sign(hi)==0:hits.append(point(r,hi,e,B,C))
    return hits


def screen(B,C,maxr):
    Rmax=3*maxr+1
    K,L,U=uniform_bound(B,C);small=direct(B,C,34)
    hits=small.copy();ratios=0
    for P,Q0 in rational_candidates(B,C,Rmax,K):
        ratios+=1
        H4=(C-B)*P**3*(P+2*Q0)-C*Q0**3*(2*P+Q0)
        H2=12*(-(C-B)*P*P+2*B*P*Q0+C*Q0*Q0)
        H1=16*((2*B-C)*Q0+(B+C)*P)
        if not H4:raise ValueError('rational limiting ratio')
        for e in (-1,1):
            for g in scales(H4,H2,e*H1,Rmax//Q0):
                R,S=g*Q0,g*P
                if (R-e)%3 or (S-e)%3:continue
                r,s=(R-e)//3,(S-e)//3
                if 34<r<=maxr and r<s:
                    hits.append(point(r,s,e,B,C))
    return dict(K=K,ratio_interval=[L,U],reduced_ratios=ratios,positive=hits)


if __name__=='__main__':
    print(json.dumps({'translated':shifted()}),flush=True)
    n=10**int(sys.argv[1])
    for r in sorted(corpus(),key=lambda x:x.denominator):
        print(json.dumps({'ratio':str(r),'max_smallest_factor_root':str(n),**screen(*r.as_integer_ratio(),n)}),flush=True)
