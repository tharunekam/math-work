"""Exact balanced repeated-context count masks. Python Cartesian arithmetic, research-only."""
from collections import Counter, defaultdict
from math import gcd, isqrt
from itertools import product
import json
SEED=[((1,14),(-17,-36)),((1,24),(-29,-62)),((1,94),(-113,-244)),((1,224),(-269,-582)),((1,264),(-317,-686)),((1,544),(-653,-1414))]
CONTEXT=[((3,2),(1,2)),((2,1),(2,3))]
TAIL=(21,26)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def bar(a): return a[0],-a[1]
def norm(a): return a[0]**2+a[1]**2
def prod(xs):
    z=(1,0)
    for x in xs: z=mul(z,x)
    return z
def real(n): return n,0
def prime(p): return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def factor(row,t,a): return prod(real(norm(f)) if j==t else (bar(f) if a else f) for j,f in enumerate(row))
def run(L,m,control):
    rows=[(p,bar(v) if control and i%2==0 else v) for i,(p,v) in enumerate(SEED[:L])]
    private=[(norm(p),norm(v)//5) for p,v in rows]
    flat=[p for row in private for p in row];assert len(set(flat))==2*L and all(prime(p) and p not in (5,13,norm(TAIL)) for p in flat)
    assert all(norm(v)%25!=0 and norm(v)%5==0 for p,v in rows)
    assert prime(norm(TAIL))
    Q=norm(TAIL)
    for row in rows:
        for f in row: Q*=norm(f)
    Q*=65**(2*m)
    def raw(t,k,l,a):
        z=prod(factor(row,(t>>i)&1,a) for i,row in enumerate(rows))
        z=prod([z,bar(TAIL) if a else TAIL]+[factor(CONTEXT[0],0,a)]*(m-k)+[factor(CONTEXT[0],1,a)]*k+[factor(CONTEXT[1],0,a)]*(m-l)+[factor(CONTEXT[1],1,a)]*l)
        assert z[0]%2==0 and z[1]%2==1
        return z
    keys=[[ (t,k,l,a) for t,k,l,a in product(range(1<<L),range(m+1),range(m+1),range(2)) if t.bit_count()%2==c and (k+l)%2==c] for c in range(2)]
    rawsets=[[raw(*key) for key in ks] for ks in keys]
    sets=[[(s*x//2,(s*y-1)//2) for x,y in zs] for s,zs in zip((1,-1),rawsets)]
    A,B=sets;n=len(A);assert n==len(B)==2**(L-1)*(m+1)**2 and len(set(A+B))==2*n
    palette=set();reverse=[set() for b in B];G=0;minimum=n;crossmax=0;crossmin=n;crosscheck=0;fibers=Counter();per_angle=[set(),set()]
    def D(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2
    for ai,a in enumerate(A):
        pin=set();cross=defaultdict(list);t,k,l,ang=keys[0][ai]
        x,y=rawsets[0][ai]
        for bi,b in enumerate(B):
            d=D(a,b);u,j,h,ang2=keys[1][bi];xx,yy=rawsets[1][bi]
            assert 4*d==x*x+y*y+xx*xx+yy*yy+2*(x*xx+y*yy) and d>0
            palette.add(d);pin.add(d);reverse[bi].add(d);G=gcd(G,d);per_angle[ang==ang2].add(d)
            if ang!=ang2:
                cross[d].append(u)
                for i,ps in enumerate(private):
                    p=ps[1-((t>>i)&1)]
                    assert (d%p==0)==bool((t^u)&(1<<i));crosscheck+=1
        assert all(len(set(us))==1 for us in cross.values())
        crossmax=max(crossmax,max(map(len,cross.values())));crossmin=min(crossmin,len(cross));fibers.update(map(len,cross.values()));minimum=min(minimum,len(pin))
    ma,mb=[dict(zip(ks,zs)) for ks,zs in zip(keys,sets)]
    selected=Counter()
    for t,k,l,a in keys[0]:
        if a:continue
        for i in range(L):
            bit=(t>>i)&1;step=1-2*bit
            for j in range(2):
                kk=k+step*(j==0);ll=l+step*(j==1)
                if not (0<=kk<=m and 0<=ll<=m):continue
                d=D(ma[t,k,l,a],mb[t^(1<<i),kk,ll,a]);selected[d]+=1
                if not control:
                    f=2*Q*norm(rows[i][j])
                    for h,row in enumerate(rows):
                        if h!=i:f*=norm(row[(t>>h)&1])
                    counts=[k,l];counts[j]-=bit
                    for h,ct in enumerate(counts):
                        rem=m-(h==j);f*=norm(CONTEXT[h][0])**(rem-ct)*norm(CONTEXT[h][1])**ct
                    assert d==f
    radius=max(map(norm,rawsets[0]+rawsets[1]));assert radius<Q**4
    return dict(L=L,m=m,control=control,n=n,K=len(palette),crossPalette=len(per_angle[0]),samePalette=len(per_angle[1]),gcd=str(G),minA=minimum,minB=min(map(len,reverse)),crossMin=crossmin,crossMaxFiber=crossmax,crossFiberHistogram=dict(fibers),decoderChecks=crosscheck,selectedEdges=sum(selected.values()),selectedPalette=len(selected),selectedMax=max(selected.values()),selectedHistogram=dict(Counter(selected.values())),rawRadius2=str(radius),Q=str(Q),completeEdges=n*n)
if __name__=='__main__':
    results=[run(L,m,c) for L,m in [(4,1),(4,3),(4,5),(4,7),(6,3)] for c in (False,True)]
    print(json.dumps(results,indent=2))
