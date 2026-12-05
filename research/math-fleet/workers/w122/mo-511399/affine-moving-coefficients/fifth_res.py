"""Exact specialization of the Sadowski fifth group element on the split-cubic family."""
from pathlib import Path
import json, gzip, sys
from math import isqrt
from sympy import symbols, sympify, fraction, factor, resultant, lambdify, divisors, sqrt_mod

BASE=Path(__file__).resolve().parent
S,W=symbols("s w")
num,den=fraction(sympify((BASE/'fifth-generic.txt').read_text(),locals={'s':S,'w':W}))
L=S**3*(S-2)*(S+1)*W**2-S*(S-2)*(2*S+1)*W+S-1
assert (den-L**2).expand()==0
assert factor(resultant(num,L,W)-16*S**12*(S-1)**3*(S+1)**4*(S**3-S**2-S-1)**2)==0
N=lambdify((S,W),num,"math")

def square(n):
    return isqrt(n) if n>=0 and isqrt(n)**2==n else None

def pell(D,n,limit):
    """All 0<=X<=limit, y>=0 with X^2-D*y^2=n for D>4 nonsquare."""
    h=isqrt(D)
    assert h>=2 and h*h!=D and n
    vmax=isqrt((limit*limit+abs(n))//D)
    found=set()
    y0=square(-n//D) if n%D==0 else None
    if y0 is not None:found.add((0,y0))
    x0=square(n)
    if x0 is not None and x0<=limit:found.add((x0,0))
    for g in divisors(abs(n)):
        g=int(g)
        if n%(g*g):continue
        target=n//(g*g)
        m=abs(target)
        for z in sqrt_mod(D,m,all_roots=True) if m>1 else [0]:
            z=int(z)
            p0,p1,q0,q1=0,1,1,0
            P,Q=-z,m
            while True:
                a=(P+h+(Q<0))//Q
                p,q=a*p1+p0,a*q1+q0
                if g*q>vmax:break
                X=m*p+z*q
                if X>0 and g*X<=limit and X*X-D*q*q==target:found.add((g*X,g*q))
                P=a*Q-P
                assert (D-P*P)%Q==0
                Q=(D-P*P)//Q
                p0,p1,q0,q1=p1,p,q1,q
    return found

def parameters(s,bound):
    P=(s-1)*(s+3)
    D=P*P+8*(s-1)
    n=-32*(s-1)
    if D<=0:
        # |D|*w² <= 4*|P|*|w|+4.  D=0 does not occur for our s.
        assert D<0
        k=min(bound,(4*abs(P)+isqrt(16*P*P+16*abs(D)))//(2*abs(D)))
        return [(w,y) for w in range(-k,k+1) if (y:=square(D*w*w-4*P*w+4)) is not None]
    h=isqrt(D)
    lim=D*bound+2*abs(P)
    if D==h*h:
        norms=set()
        for f0 in divisors(abs(n)):
            for f in [int(f0),-int(f0)]:
                e=n//f
                if (e+f)%2 or (e-f)%(2*h):continue
                X,y=(e+f)//2,(e-f)//(2*h)
                if 0<=X<=lim and y>=0:norms.add((X,y))
    else:norms=pell(D,n,lim)
    out=set()
    for X,y in norms:
        for z in {X,-X}:
            if (z+2*P)%D:continue
            w=(z+2*P)//D
            if abs(w)<=bound:
                assert y*y==D*w*w-4*P*w+4
                out.add((w,y))
    return sorted(out)

def solve(s,direct=0):
    A=s**3*(s-2)*(s+1);B=-s*(s-2)*(2*s+1);C=s-1
    assert A
    M=abs(16*(s-1)**3*(s+1)**4*(s**3-s*s-s-1)**2)
    bound=(abs(B)+isqrt(B*B+4*abs(A)*(M+abs(C))))//(2*abs(A))
    rows=parameters(s,bound)
    if direct:
        h=min(direct,bound)
        D=(s*s-1)*(s*s+4*s-1);P=(s-1)*(s+3)
        check={(w,y) for w in range(-h,h+1) if (y:=square(D*w*w-4*P*w+4)) is not None}
        assert check=={r for r in rows if abs(r[0])<=h},(s,check,rows)
    candidates=[]
    for w,y in rows:
        v=(s-1)*w
        b=s*s*(s+1)*w-2*s-1;c=1+v*b
        if v<2 or b<=1:continue
        total=(s+1)*(s*s+2*s-1)*w-2*s-4
        if (total+(s+1)*y)%2:continue
        marks=sorted({v-1,s*s*v-2*s+1,(total+(s+1)*y)//2,(total-(s+1)*y)//2})
        if len(marks)!=4 or min(marks)<=0:continue
        assert all(square((1+x)*(1+b*x)*(1+c*x)) is not None for x in marks)
        l=A*w*w+B*w+C;num=N(s,w)
        if not l:
            candidates.append([w,y,'infinity']);continue
        if num%(l*l):
            candidates.append([w,y,None]);continue
        assert M%l==0
        x=num//(l*l)
        if x>0:assert square((1+x)*(1+b*x)*(1+c*x)) is not None
        candidates.append([w,y,x,marks])
    return [s,bound,len(rows),candidates]

if __name__=='__main__':
    outpath=Path(sys.argv[2])
    lim=int(sys.argv[1]); stats=dict(slopes=0,conic_parameters=0,four_mark_fibers=0,positive_new=[],integral_finite=0,limits=[3,lim],negative_limits=[-lim,-2],direct_test_through_slope=128,direct_test_w=2000)
    with gzip.open(outpath,"wt") as f:
        for m in range(2,lim+1):
            for s in ([-m] if m==2 else [m,-m]):
                row=solve(s,2000 if m<=128 else 0)
                print(json.dumps(row,separators=(',',':')),file=f)
                stats['slopes']+=1;stats['conic_parameters']+=row[2];stats['four_mark_fibers']+=len(row[3])
                for w,y,x,*rest in row[3]:
                    if isinstance(x,int):
                        stats['integral_finite']+=1
                        if x>0 and x not in rest[0]:
                            rec=[s,w,y,x,rest[0]]
                            stats['positive_new'].append(rec);print('NEW FIFTH:',rec,flush=True)
    print(json.dumps(stats,sort_keys=True,indent=2))
