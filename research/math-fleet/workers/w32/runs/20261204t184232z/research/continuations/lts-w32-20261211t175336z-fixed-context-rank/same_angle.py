"""Single-angle escape, exact full and anchored residual palettes; research only."""
from context_counts import *
from fractions import Fraction

def run_same(L,m,control):
    rows=[(p,bar(v) if control and i%2==0 else v) for i,(p,v) in enumerate(SEED[:L])]
    priv=[(norm(p),norm(v)//5) for p,v in rows]
    def C(k,l):return prod([factor(CONTEXT[0],0,0)]*(m-k)+[factor(CONTEXT[0],1,0)]*k+[factor(CONTEXT[1],0,0)]*(m-l)+[factor(CONTEXT[1],1,0)]*l)
    cs={(k,l):C(k,l) for k,l in product(range(m+1),repeat=2)}
    def raw(t,k,l):return prod([TAIL,cs[k,l]]+[factor(r,(t>>j)&1,0) for j,r in enumerate(rows)])
    ks=[[ (t,k,l) for t,k,l in product(range(1<<L),range(m+1),range(m+1)) if t.bit_count()%2==c and (k+l)%2==c] for c in range(2)]
    rawmaps=[{key:raw(*key) for key in keys} for keys in ks]
    coords=[{key:(s*z[0]//2,(s*z[1]-1)//2) for key,z in zmap.items()} for s,zmap in zip([1,-1],rawmaps)]
    A,B=[list(c.values()) for c in coords];n=len(A);assert len(B)==n and len(set(A+B))==2*n
    def d(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
    full=set();minA=n;rev=[set() for _ in B];G=0
    for a in A:
        pin=set()
        for j,b in enumerate(B):
            dd=d(a,b);assert dd>0;pin.add(dd);rev[j].add(dd);G=gcd(G,dd)
        full.update(pin);minA=min(minA,len(pin))
    answers=[];checks=0
    for i in range(L):
        F=Counter();residuals={};support=Counter();fibers=defaultdict(list);weight=Fraction(0)
        Q=norm(TAIL)
        for h,row in enumerate(rows):
            if h!=i:Q*=norm(row[0])*norm(row[1])
        for b in [0,1]:
            a=mul(factor(rows[i],b,0),cs[0,0]);pals=Counter()
            for k,l in cs:
                if (k+l)%2!=1:continue
                v=mul(factor(rows[i],1-b,0),cs[k,l]);R=norm((a[0]+v[0],a[1]+v[1]));assert R>0
                residuals[b,k,l]=R;pals[R]+=1
            F[b]=max(pals.values())
        M=max(F.values());Mmax=max(residuals.values());sep=sum(min(priv[h])>Mmax for h in range(L) if h!=i)
        for t in range(1<<L):
            if t.bit_count()%2:continue
            b=(t>>i)&1;v=t^(1<<i)
            f=1
            for h,row in enumerate(rows):
                if h!=i:f*=norm(row[(t>>h)&1])
            for k,l in cs:
                if (k+l)%2!=1:continue
                R=residuals[b,k,l];dd=d(coords[0][t,0,0],coords[1][v,k,l]);assert 4*dd==Q*f*R
                mask=0
                for h in range(L):
                    if h!=i and R%priv[h][1-((t>>h)&1)]==0:mask|=1<<h
                budget=mask.bit_count();support[budget]+=1;weight+=Fraction(1,M*2**budget);fibers[dd].append((t,mask));checks+=1
        for items in fibers.values():
            for t,mask in items:
                for v,_ in items:
                    diff=(t^v)&~(1<<i);assert diff&~mask==0
            assert len(items)<=M*2**min(mask.bit_count() for _,mask in items)
        assert sum(map(len,fibers.values()))==n and len(fibers)>=weight
        answers.append(dict(row=i,anchorPalette=len(fibers),edges=n,maxFiber=max(map(len,fibers.values())),contextMaxFiber=M,contextMaxResidual=str(Mmax),separatedRows=sep,budgetHistogram=dict(support),weightedLowerBound=str(weight)))
    return dict(L=L,m=m,control=control,n=n,K=len(full),gcd=str(G),minA=minA,minB=min(map(len,rev)),completeEdges=n*n,anchorChecks=checks,anchors=answers)
if __name__=='__main__':print(json.dumps([run_same(L,m,c) for L,m in [(4,1),(4,3),(4,5),(4,7),(6,3)] for c in (False,True)],indent=2))
