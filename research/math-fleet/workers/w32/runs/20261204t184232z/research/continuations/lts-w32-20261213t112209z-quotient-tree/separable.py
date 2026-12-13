"""Exact coefficient and balanced separable delayed-alphabet verification."""
from collections import Counter
from math import comb, gcd
import json
from replay import add,sub,mul,norm,tree,pin_stats

def coeff_certificate():
    # P(x)=(1+x^7+x^14)^9-(1+x^9)^14, reciprocal of formal degree 126.
    c=[0]*127
    for a in range(10):
        for b in range(10-a):
            c[7*a+14*b]+=comb(9,a)*comb(9-a,b)
    for a in range(15): c[9*a]-=comb(14,a)
    assert c==c[::-1]
    d=[sum(c[j]*comb(j,i) for j in range(i,127)) for i in range(127)]
    assert all(x>=0 for x in d)
    assert d[0]==3299 and d[119]==9 and not any(d[120:])
    return dict(original=c,shifted=d,positive=sum(x>0 for x in d),nonzero_degree=119)

def case(as_,target):
    gs=[(a,1) for a in as_]; k=len(gs); W=[]; P=1
    for g in gs:P*=norm(g)
    for j in range(k+1):
        w=(1,0)
        for l,g in enumerate(gs):w=mul(w,g if l<j else (g[0],-g[1]))
        W.append(w)
    A={(0,0)}
    for j in range(k):
        C=[(0,0),(1,0),(0,1),(1,1)]
        if j:
            g=gs[j-1];p=norm(gs[j-2]) if j>=2 else 1
            v=1 if j==1 else target*pow((gs[j-2][0]+g[0])%p,-1,p)%p
            if j>=2 and 2*v>p:v-=p
            hv=(g[0]*v,-v); C=[(0,0),(1,0),hv,add((1,0),hv)]
        A={add(a,mul(c,W[j])) for a in A for c in C}
    A=sorted(A);B=[add(a,W[k]) for a in A];n=len(A);assert n==4**k and set(A).isdisjoint(B)
    H=Counter();V=Counter();ha=[];hb=[Counter() for _ in B]
    for a in A:
        h=Counter()
        for j,b in enumerate(B):
            d=sub(a,b);l=norm(d);V[d]+=1;h[l]+=1;hb[j][l]+=1
        H.update(h);ha.append(h)
    check=Counter()
    for h in hb:check.update(h)
    assert H==check
    G=0;hash_=0
    for l in sorted(H):G=gcd(G,l);hash_=(hash_*1000003+l+H[l])%2305843009213693951
    R2=max(map(norm,A+B))
    return {'as':as_,'target':target,'n':n,'edges':n*n,'K':len(H),'V':len(V),'gcd':str(G),'P':str(P),'R2':str(R2),'subperiod':R2<P*P,'pinsA':pin_stats(ha),'pinsB':pin_stats(hb),'treeA':tree(A,gs[::-1]),'treeB':tree(B,gs[::-1]),'hash':str(hash_)}

if __name__=='__main__':
    cases=[case(a,t) for a in [[4,4,4,4],[4,4,4,4,4],[4,10,54],[4,10,54,1004],[4,10,54,1004,10006]] for t in (2,3)]
    print(json.dumps({'coefficients':coeff_certificate(),'cases':cases},sort_keys=True,separators=(',',':')))
