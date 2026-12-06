"""Independent binary-grid/projective verification on all four Vega variants."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np

HERE=Path(__file__).parent
Q=1 << 18
S=1 << 22
TAIL={(0,0):(20,21,22,24,28,36,52,84,148),(0,1):(20,21,22,24,28,36),
      (1,0):(20,21,22,24,28,36,52,84),(1,1):(20,21,22,24,28,36,52,84,148)}


def original(i, a, b):
    c=3*i-1
    a,b=sorted((a,b))
    if b<c:
        return i<=b-a<=2*i-1
    b-=c
    if a<c:
        return b<6 and a//i==b%3
    a-=c
    if b<6:
        return (b-a)%6 in (1,5)
    if a<6:
        return b==6+a%2
    return a!=b


def inverse_entry(i,a,b):
    c=3*i-1
    a,b=sorted((a,b))
    if b<c:
        if (a,b)==(0,2*i-1):
            return -1
        return int(a==b or b-a in (i,c-i))
    b-=c
    if a<c:
        if b>=6:return 0
        return int((a!=0 or b%3==0) and (a!=2*i-1 or b%3==1))
    a-=c
    if b<6:
        return i-1+int(a==b and a%3!=2)-int(a%3==2 and b-a==3)
    if a<6:
        return int(b==6+a%2)
    return 1 if a==b else -1


def blocks(i,mu,nu,compact):
    c=3*i-1
    cut=(([c+7] if mu else [])+([2*i-1] if nu else []))
    v=[x for x in range(c+8) if x not in cut]
    full=np.array([[inverse_entry(i,a,b)-sum(inverse_entry(i,a,h)*inverse_entry(i,h,b)
                   for h in cut) for b in v] for a in v],dtype=np.int64)
    A=np.array([[original(i,a,b) for b in v] for a in v],dtype=np.int64)
    mass=full.sum(axis=0)//3
    assert np.array_equal(A@full, mass[None,:]+np.eye(len(v),dtype=np.int64))
    assert np.all(A@mass==9*i-6-mu-nu)
    negative={tuple(sorted((int(a),int(b)))) for a,b in np.argwhere(full<0)}
    assert len(negative)==2-mu-nu and all(full[a,b]==-1 for a,b in negative)
    ends={p for edge in negative for p in edge}
    rays=[[(a,1),(b,1)] for a,b in sorted(negative)]
    for j in range(len(v)):
        if j in ends:continue
        choices=[]
        for a,b in sorted(negative):
            choices.append([None]+([(b,int(full[a,j]))] if full[a,j]>0 else [])
                           +([(a,int(full[b,j]))] if full[b,j]>0 else []))
        rays.extend([[(j,1)]+[p for p in extra if p is not None] for extra in product(*choices)])
    def label(a):
        if a>=c:return (3,a-c)
        g,r=divmod(a,i)
        return (g,r if r<=7 else r-i)
    def key(ray):return tuple(sorted((label(v[j]),am) for j,am in ray))
    rays=sorted((r for r in rays if not compact or all(v[j]>=c or v[j]%i<=7 or v[j]%i>=i-5 for j,_ in r)),key=key)
    R=np.stack([sum(am*full[:,j] for j,am in ray) for ray in rays])
    assert R.min()>=0
    labels=[a//i if a<c else 3+a-c for a in v]
    groups=sorted(set(labels))
    idx={g:np.flatnonzero(np.array(labels)==g) for g in groups}
    G={g:R[:,ix].sum(axis=1) for g,ix in idx.items()}
    P={}
    for a,b in product(groups,repeat=2):
        sa,sb=idx[a],idx[b]
        sub=A[np.ix_(sa,sb)]
        if sub.any():P[a,b]=R[:,sa]@sub@R[:,sb].T
    Z=sum(G.values())
    return [key(r) for r in rays],G,P,np.outer(Z,Z)


def fractions(G,dG,order,k):
    # Finite endpoint k=i-20, or the genuine projective endpoint (0:1).
    z=sum(G.values())
    dz=sum(dG.values())
    remaining=z.copy()
    slope=dz.copy()
    answer={}
    for g in order:
        n,m=remaining,2*G[g]
        a,b=slope,2*dG[g]
        def fraction(j):
            if k is not None:
                num,den=int(n[j]+k*a[j]),int(m[j]+k*b[j])
            elif b[j]>0:
                num,den=int(a[j]),int(b[j])
            elif a[j]!=0:
                return Q if m[j]>0 and a[j]>0 else 0
            else:
                num,den=int(n[j]),int(m[j])
            return max(0,min(Q,-((-Q*num)//den))) if den>0 else 0
        answer[g]=np.array([fraction(j) for j in range(z.size)],dtype=np.int64)
        remaining=remaining-2*G[g]
        slope=slope-2*dG[g]
    return answer


def coeff(p0,p1,p3):
    # 12 times homogeneous forms at (u,v),(r,s), index=20+v/u.
    # Values at increments 0,1,3 determine this polarized quadratic.
    return 12*p0, 9*p1-8*p0-p3, 2*p3-6*p1+4*p0


def audit_case(mu,nu,plans):
    N=sum(m for m,_ in plans)
    assert 0<N<=(1<<20)
    checks=0;worst=Fraction(0);rows=[]
    def check_interval(G,dG,P,Z,L,R):
        nonlocal checks,worst
        groups=sorted(G)
        cap={h:np.zeros_like(Z[0]) for h in P}
        assert Q*Q*N + (Q*Q//S)*N < 2**63
        for count,order in plans:
            assert count>0 and sorted(order)==groups
            left=fractions(G,dG,order,L)
            right=left if R==L else fractions(G,dG,order,R)
            top={g:np.maximum(left[g],right[g]) for g in groups}
            for a,b in P:cap[a,b]+=count*np.outer(top[a],top[b])
        divisor=(Q*Q//S)*N
        hi={key:(v+divisor-1)//divisor for key,v in cap.items()}
        upper=[np.zeros_like(Z[0]) for _ in range(3)]
        for key in hi:
            for j in range(3):upper[j]+=hi[key]*P[key][j]
        # Establish integer safety independently, before multiplying by endpoint coordinates.
        abs_bound=max(1,2*max(1,L,0 if R is None else R)**2)
        assert 3*abs_bound*25*max(int(abs(x).max()) for x in upper)<2**63
        assert 3*abs_bound*S*max(int(abs(x).max()) for x in Z)<2**63
        assert min(int(v.min()) for v in hi.values())>=0 and max(int(v.max()) for v in hi.values())<=S
        h0=(1,L);h1=(0,1) if R is None else (1,R)
        points=[(h0,h0)] if L==R else [(h0,h0),(h0,h1),(h1,h1)]
        margin=Fraction(1)
        for (u,v),(r,s) in points:
            def polar(T): return (u*r)*T[0]+(u*s+r*v)*T[1]+(v*s)*T[2]
            n,d=polar(upper),polar(Z)
            assert np.all(d>=0) and np.all(25*n<=d*S)
            assert np.all(25*n[d>0]<d[d>0]*S)
            # Use integers to find the exact maximum without float division.
            loc=Fraction(0)
            for a,b in zip(n.flat,d.flat):
                ai,bi=int(a),int(b)
                if bi and ai*loc.denominator>loc.numerator*bi:loc=Fraction(ai,bi)
            upper_ratio=loc/(2*S)
            margin=min(margin,Fraction(1,50)-upper_ratio)
            worst=max(worst,upper_ratio)
            checks+=d.shape[0]*(d.shape[0]+1)//2
        return str(margin)
    for i in range(4,20):
        _,G,P,Z=blocks(i,mu,nu,False)
        zero=np.zeros_like(Z)
        check_interval(G,{g:np.zeros_like(v) for g,v in G.items()},
                       {h:(p,zero,zero) for h,p in P.items()},(Z,zero,zero),0,0)
    samples=[blocks(i,mu,nu,True) for i in (20,21,23,29)]
    assert all(x[0]==samples[0][0] for x in samples)
    G=samples[0][1]; dG={g:samples[1][1][g]-v for g,v in G.items()}
    for n,x in zip((0,1,3,9),samples):
        for g in G:
            assert np.all(dG[g]>=0) and np.array_equal(G[g]+n*dG[g],x[1][g])
            assert np.all((G[g]>0)|(dG[g]==0))
    P={h:coeff(*(x[2][h] for x in samples[:3])) for h in samples[0][2]}
    Z=coeff(*(x[3] for x in samples[:3]))
    n=9
    for h,(p,q,r) in P.items():assert np.array_equal(p+2*n*q+n*n*r,12*samples[3][2][h])
    assert np.array_equal(Z[0]+2*n*Z[1]+n*n*Z[2],12*samples[3][3])
    starts=TAIL[mu,nu]
    for l,r in zip(starts,(*starts[1:],None)):
        rows.append((l,r,check_interval(G,dG,P,Z,l-20,None if r is None else r-20)))
    return {"variant":[mu,nu],"orders":len(plans),"tracked_rays":len(samples[0][0]),"projective_intervals":rows,
            "symmetric_scalar_checks":checks,"upper":str(worst),"strict_margin":str(Fraction(1,50)-worst)}

if __name__=='__main__':
    packet=(HERE/'all-index-one-third-block-orders.json').read_bytes()
    cases=json.loads(packet)["cases"]
    assert {(r['mu'],r['nu']) for r in cases}==set(product(range(2),repeat=2))
    results=[audit_case(c["mu"],c["nu"],c["mixture"]) for c in cases]
    print(json.dumps({"packet":sha256(packet).hexdigest(),"price_grid":Q,"joint_grid":S,"cases":results,
                      "intervals":sum(len(x["projective_intervals"]) for x in results),
                      "scalar_checks":sum(x["symmetric_scalar_checks"] for x in results),
                      "strict_upper":str(max(Fraction(x["upper"]) for x in results))},indent=2))
