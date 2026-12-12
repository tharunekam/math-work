from itertools import product
from math import gcd, prod
from collections import Counter
import json

SPECS=[
 ([(13,17)],2,5,(2,1),24,[(29,37),(1009,1013),(1000033,1000037)]),
 ([(13,17)],3,5,(2,1),80,[(29,37,41),(1009,1013,1021),(1000033,1000037,1000081)]),
 ([(13,17)],2,8,(2,1),100,[(29,37),(10009,10061),(1000033,1000037)]),
 ([(5,13),(17,29)],2,4,(1,1),48,[(37,61),(1000033,1000081),(100000037,100000081)]),
 ([(13,17),(29,37)],2,5,(2,1),24,[(41,53),(1000033,1000037),(100000037,100000073)])]

def run():
    out=[]
    for groups,g,k,(u,v),q,moduli in SPECS:
        ps=tuple(p for pair in groups for p in pair); T=prod(ps); h=len(groups)
        tags=[[],[]]
        for t in range(2**h):
            bits=[(t>>j)&1 for j in range(h)]
            for side in range(2):
                rr=tuple(x for b in bits for x in ((b,b) if not side else (b,1-b)))
                r=sum(b*(T//p)*pow(T//p,-1,p) for p,b in zip(ps,rr))%T
                tags[side].append(r)
        grid=list(product(range(k),repeat=2)); full=list(product(grid,repeat=g))
        def subset(words):return [words[i*len(words)//q] for i in range(q)]
        target=[]
        for r in tags[1]:
            D=gcd(r,T); R=T//D; c=r//D
            local=[(x,y) for x,y in grid if complex_divides(c+R*x,R*y,u,v)]
            target.append(list(product(local,repeat=g)))
        for P in moduli:
            Q=prod(P); W=tuple(Q//p for p in P); S=sum(W)
            assert gcd(S,T)==1
            def build(side,control):
                return [(t,r,tuple((r+T*x,T*y) for x,y in word)) for t,r in enumerate(tags[side]) for word in subset(full if side==0 or control else target[t])]
            for control in (False,True):
                A=build(0,control); B=build(1,control)
                def physical(o):return tuple(sum(w*xy[j] for w,xy in zip(W,o[2])) for j in range(2))
                assert len(set(map(physical,A+B)))==len(A+B)
                palette=set(); pins=Counter(); common=0; maxnorm=max(sum(x*x for x in physical(o)) for o in A+B)
                for i,a in enumerate(A):
                    for b in B:
                        dx,dy=zip(*[(x2-x1,y2-y1) for (x1,y1),(x2,y2) in zip(a[2],b[2])])
                        norm=sum(W[j]*W[l]*(dx[j]*dx[l]+dy[j]*dy[l]) for j in range(g) for l in range(g))
                        assert norm>0
                        palette.add(norm);common=gcd(common,norm)
                        D=gcd(b[1]-a[1],T)
                        assert norm%(D*D)==0 and gcd(norm,T)==D
                        if i==0:pins[b[0],norm]+=1
                assert len(pins)==len(B)
                # Independent candidate enumeration: enumerate every horizontal tuple,
                # then test each row for a vertical digit and the global residue.
                locsum=globsum=improved=0; maxloc=maxglob=0
                for (tag,N),cnt in pins.items():
                    r=tags[1][tag]; D=gcd(r,T);R=T//D;c=r//D;L=N//(D*D)
                    candidates=[]
                    for xs in product(range(k),repeat=g):
                        if all(any((W[j]**2*((c+R*x)**2+(R*y)**2)-L)%P[j]==0 for y in range(k)) for j,x in enumerate(xs)):
                            candidates.append(xs)
                    glob=sum(((c*S+R*sum(w*x for w,x in zip(W,xs)))**2-L)%(R*R)==0 for xs in candidates)
                    loc=len(candidates); assert cnt<=2*glob<=2*loc
                    locsum+=loc;globsum+=glob;improved+=glob<loc;maxloc=max(maxloc,loc);maxglob=max(maxglob,glob)
                out.append(dict(groups=groups,g=g,k=k,P=P,control=control,n=len(A),K=len(palette),edges=len(A)*len(B),firstPin=len(pins),maxFiber=max(pins.values()),maxLocal=maxloc,maxGlobal=maxglob,improved=improved,localSum=locsum,globalSum=globsum,spectrumGCD=str(common),subperiod=maxnorm<Q*Q,subtenth=100*maxnorm<Q*Q))
    return out

def complex_divides(x,y,u,v):
    n=u*u+v*v
    return (u*x+v*y)%n==0 and (u*y-v*x)%n==0

if __name__=='__main__':print(json.dumps(run(),indent=2))
