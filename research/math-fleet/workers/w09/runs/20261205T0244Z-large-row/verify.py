import sys,json,math,hashlib,itertools
from collections import Counter
from fractions import Fraction
model,rows=sys.argv[1:3];m=json.load(open(model));T,H,A,B=(m[k] for k in ('tail_labels','head_labels','tail_components','head_components'));N=len(T);assert N==len(H)==len(A)==len(B);K=m['chain_components'];counts=Counter();seen=set();sample={};
def replay(es):
    out={};inc=set()
    for t,h in es:
        u,v=A[t],B[h];assert u not in out and v not in inc and u!=v;out[u]=v;inc.add(v)
    for u in out:
        visited=set()
        while u in out:
            assert u not in visited;visited.add(u);u=out[u]
with open(rows) as f:
    for line in f:
        k,*raw=map(int,line.split());assert len(raw)==2*k and 3<=k<=8
        es=tuple(zip(raw[::2],raw[1::2]));assert len(set(raw[::2]))==k and len(set(raw[1::2]))==k
        assert all(0<=t<N and 0<=h<N for t,h in es);poles={T[t]+H[h] for t,h in es};assert len(poles)==1;s=poles.pop();ds=[H[h]-T[t] for t,h in es];assert len(set(map(abs,ds)))==k and 0 not in ds
        z=math.prod(ds);w=[z//d for d in ds];assert sum(w)==0
        for q in range(3,min(k-3,k//2)+1):
            for subset in itertools.combinations(w,q):assert sum(subset)!=0
        replay(es);key=tuple(sorted(es));assert key not in seen;seen.add(key);counts[(k,s%2)]+=1
        if k>=7 and (k,s%2) not in sample:
            assert sum((Fraction(1,d) for d in ds),Fraction())==0
            sample[k,s%2]=dict(pole=s,spans=ds,edges=[[T[t],H[h]] for t,h in es])
print(json.dumps({'rows':len(seen),'counts':{f'{k}-{p}':v for (k,p),v in sorted(counts.items())},'examples':{f'{k}-{p}':v for (k,p),v in sample.items()},'rows_sha256':hashlib.sha256(open(rows,'rb').read()).hexdigest(),'model_sha256':hashlib.sha256(open(model,'rb').read()).hexdigest()}))
