import itertools as it, math, json, hashlib
import numpy as np
from small_flow_search import kernel
from collections import Counter

def test(q,rows):
    local=list(it.product(range(-(q-1),q),repeat=2))
    W=np.array([w for w in it.product(local,repeat=4) if sum(sum(z) for z in w)%2],dtype=np.int64)
    norms=np.sum(W*W,axis=2)
    G=np.stack([np.sum(W[:,i]*W[:,j],axis=1) for i,j in it.combinations(range(4),2)],axis=1)
    V=np.unique(np.hstack((norms,G)),axis=0)
    out=[]
    for m,v,ab in rows:
        v=np.array(v,dtype=np.int64); i=np.flatnonzero(v)[0]; g=V[:,4:]; z=g*v[i]-g[:,i:i+1]*v
        K=len(np.unique(np.hstack((V[:,:4],z)),axis=0))
        out.append(dict(anchors=ab,kernel=v.tolist(),gram=len(V),palette=K,mergers=len(V)-K))
    return out

def actual(q,ab):
    roots=sum([list(a) for a in ab],[]);M=math.lcm(*range(1,max(roots)-min(roots)+1));T=1+M*(max(roots)+100)
    qs=[(T-M*a)*(T-M*b) for a,b in ab];P=math.prod(qs); w=[P//Q for Q in qs]
    assert all(math.gcd(Q,R)==1 for Q,R in it.combinations(qs,2))
    # enumerate every odd-parity attainable difference word, since q odd and one even point removed only the extremal all-zero-corner word needs separate treatment; its remaining realizations exist for odd parity
    local=list(it.product(range(-(q-1),q),repeat=2)); D=set()
    for word in it.product(local,repeat=4):
        if sum(sum(z) for z in word)%2:
            a=sum(z*c[0] for z,c in zip(w,word));b=sum(z*c[1] for z,c in zip(w,word));D.add(a*a+b*b)
    A=[];B=[]
    for word in it.product(it.product(range(q),repeat=2),repeat=4):
        p=tuple(sum(z*c[k] for z,c in zip(w,word)) for k in range(2)); par=sum(sum(z) for z in word)%2
        if not par and all(c==(0,0) for c in word): continue
        (B if par else A).append(p)
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    # Direct complete cross palette; independent of the difference-word enumeration.
    E={(a-c)**2+(b-d)**2 for a,b in A for c,d in B}
    assert E==D and math.gcd(*E)==1
    return dict(n=len(A),K=len(E),pairs=len(A)*len(B),gcd=math.gcd(*E),digest=hashlib.sha256(('\n'.join(map(str,sorted(E)))+'\n').encode()).hexdigest(),subperiod=max(abs(a)+abs(b) for a,b in A+B)<P)
if __name__=='__main__':
    rows=json.load(open('small-flow-search-results.json'))['minima']
    out=test(3,rows)
    # Only check the best actually realized extra merger; tie-break by the saved candidate order.
    best=max(out,key=lambda x:x['mergers']);best['actual']=actual(3,best['anchors'])
    print(json.dumps(out,separators=(',',':')))
