from itertools import product, combinations
from collections import defaultdict, Counter
from math import prod,gcd,log,sqrt,isqrt
import json

POOLS=[[(2,1),(3,2),(4,1),(5,2)],[(2,1),(3,2),(28,15),(23,22),(30,11),(32,3)],[(10,1),(10,3),(8,7),(11,4),(232,215),(291,124),(310,63),(253,190)],[(100,3),(89,46),(94,35),(87,50),(93,38),(2900,1261),(2579,1830),(2720,1613),(3158,165),(2785,1498)]]

def norm(a): return a[0]*a[0]+a[1]*a[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def center(x,P): return (x+P//2)%P-P//2

def build(pool,kind,layout,shift):
    ps=[norm(z) for z in pool]; P=prod(ps); U=[]; V=[]
    for j,((a,b),p) in enumerate(zip(pool,ps)):
        c=P//p
        if kind=='legacy': x,y=a*c,b*c
        elif kind=='unit':
            e=c*pow(c,-1,p); x,y=center(a*pow(b,-1,p)*e,P),center(e,P)
        elif kind=='quarter':
            w=max(1,p//(4*a)); x,y=center(a*c*w,P),center(b*c*w,P)
        else: raise ValueError(kind)
        rot=layout=='alternating' and j%2 or layout=='split' and j>=len(ps)//2
        U.append((0,x) if rot else (x,0)); V.append((y,0) if rot else (0,y))
    def cloud(W):
        return [(sum(s*w[0] for s,w in zip(sign,W)),sum(s*w[1] for s,w in zip(sign,W))) for sign in product((-1,1),repeat=len(ps))]
    sx,sy=(P//7,P//11) if shift else (0,0)
    def lift(S):return [(center(x+sx,P),center(y+sy,P)) for x,y in S]
    a,b=lift(cloud(U)),lift(cloud(V))
    A=[z for z in a if 4*norm(z)<P*P]; B=[z for z in b if 4*norm(z)<P*P]
    n=min(len(A),len(B)); A=sorted(A,key=lambda z:(norm(z),z))[:n];B=sorted(B,key=lambda z:(norm(z),z))[:n]
    return ps,A,B

def census(ps,A,B):
    P=prod(ps); n=len(A); assert len(B)==n and len(set(A+B))==2*n
    R2=max(map(norm,A+B)); assert 4*R2<P*P
    tags=[]
    for p in ps:
        a=set((x%p,y%p) for x,y in A);b=set((x%p,y%p) for x,y in B)
        assert len(a)<=2 and len(b)<=2
        assert all(norm(sub(x,y))%p==0 and x!=y for x,y in product(a,b))
        assert all(norm(sub(x,y))%p for S in (a,b) for x,y in combinations(S,2))
        tags.append((len(a),len(b)))
    palette=set(); totals=[]
    for S,V in ((A,B),(B,A)):
        hits=defaultdict(list); maximum=0; T=0
        for i,a in enumerate(S):
            f=defaultdict(list)
            for j,b in enumerate(V):
                L=norm(sub(a,b)); assert L>0 and L%P==0
                f[L].append(j); palette.add(L)
            maximum=max(maximum,max(map(len,f.values())))
            for ids in f.values():
                for j,k in combinations(ids,2):hits[j,k].append(i);T+=1
        weights=[0]*len(ps); maxM=0; qpositive=0; mpairs=0; strict=0; checks=0; sharp=0
        for (j,k),ids in hits.items():
            h=sub(V[k],V[j]); g=gcd(abs(h[0]),abs(h[1]));u=(h[0]//g,h[1]//g);Q=1
            M=len(ids);maxM=max(maxM,M);mpairs+=M>1
            for t,p in enumerate(ps):
                if h[0]%p==h[1]%p==0:Q*=p;weights[t]+=M
            assert g%Q==0 and norm(u)%Q==0
            qpositive+=Q>1
            a0=S[ids[0]]; ss=[]
            for i in ids:
                a=S[i]; d=sub(a,a0); assert dot(d,u)==0 and 2*dot(sub(a,V[j]),u)==g*norm(u)
                if u[0]: assert d[1]%(Q*u[0])==0; s=d[1]//(Q*u[0])
                else: assert d[0]%(-Q*u[1])==0; s=d[0]//(-Q*u[1])
                assert d==(-Q*s*u[1],Q*s*u[0]);ss.append(s);checks+=1
            assert len(set(ss))==M
            if M>1:
                span=max(ss)-min(ss)
                assert span*span*Q*Q*norm(u)<=4*R2
                for p in ps:
                    if Q%p:assert len({s%p for s in ss})<=2
                assert span**(2*(M-1)) >= (P//Q)**(M-2)
                sharp+=span**(2*(M-1))==(P//Q)**(M-2)
                assert (4*R2)**(M-1)>=Q**(2*M-1)*P**(M-2)
                strict+=Q>1
        W=sum(w*log(p) for w,p in zip(weights,ps));L=log(P); r=log(4*R2)/2
        assert W+1e-7>= (T/2-n*n/4)*L
        assert W<=T*(r-L/2)+n*(n-1)/2*L+1e-7
        assert T*(L-r)<=(n*n/4+n*(n-1)/2)*L+1e-7
        totals.append(dict(T=T,secant_pairs=len(hits),max_fiber=maximum,max_bisector=maxM,nontrivial_Q=qpositive,multi_pin_pairs=mpairs,multi_pin_Q=strict,checks=checks,sharp_span=sharp,weights=weights))
    K=len(palette); assert all(n**3<=K*(n*n+2*t['T']) for t in totals)
    L=log(P); delta=(L-log(4*R2)/2)/L; bound=n/(1+(1.5-1/n)/delta)
    assert K+1e-7>=bound
    return dict(n=n,K=K,P=str(P),R2=str(R2),gcd=str(prod([1]) if not palette else gcd(*palette)),delta=delta,bound=bound,tags=tags,totals=totals)

def main():
    out=[]
    for i,pool in enumerate(POOLS):
        for kind,layout,shift in [('legacy','alternating',False),('unit','alternating',False),('quarter','split',False),('unit','split',True),('unit','axis',False)]:
            ps,A,B=build(pool,kind,layout,shift)
            r=census(ps,A,B); r.update(pool=i,kind=kind,layout=layout,shift=shift);out.append(r)
            print(i,kind,layout,shift,r['n'],r['K'],round(r['delta'],4),[(t['max_fiber'],t['max_bisector'],t['multi_pin_Q']) for t in r['totals']],flush=True)
    with open('results.json','w') as f:json.dump(out,f,indent=2);f.write('\n')
if __name__=='__main__':main()
