"""Exact search for actual norm coincidences beyond autocorrelation in d=3 parity cube."""
import itertools as it
from math import isqrt
import numpy as np
import json
D=8; d=3
E=list(it.product((-1,0,1),repeat=d)); eidx={e:i for i,e in enumerate(E)}
S=list(it.product((0,1),repeat=d)); pairidx=[[eidx[tuple(x-y for x,y in zip(s,t))] for t in S] for s in S]
A=[v for v in it.product((0,1),repeat=D) if sum(v)%2==0]
B=[v for v in it.product((0,1),repeat=D) if sum(v)%2==1]
# Enumerate every cross edge once to create the attained autocorrelation labels.
def formal(a,b):
    w=[x-y for x,y in zip(a,b)]; c=[0]*len(E)
    for s,x in enumerate(w):
        if x:
            for t,y in enumerate(w):
                if y:c[pairidx[s][t]]+=x*y
    return tuple(c)
labels=sorted({formal(a,b) for a in A for b in B}); assert len(labels)==793
F=np.array(labels,dtype=np.int64)
edgeidx=np.array([[{k:i for i,k in enumerate(labels)}[formal(a,b)] for b in B] for a in A])
J=[tuple(i for i,x in enumerate(e) if x) for e in E]
js=sorted(set(J)); groups=[[k for k,t in enumerate(J) if t==j] for j in js]
def mul(z,w):
    a,b=z;c,d=w;return a*c-b*d,a*d+b*c

def evaluate(pi):
    coeff=[]
    for e in E:
        z=(1,0)
        for k,v in enumerate(e):
            if v:z=mul(z,(pi[k][0],v*pi[k][1]))
        coeff.append(z[0])
    out=np.stack([F[:,g]@np.array([coeff[k] for k in g],dtype=np.int64) for g in groups],axis=1)
    return out

def pool(count):
    out=[];p=5
    while len(out)<count:
        if all(p%k for k in range(2,isqrt(p)+1)):
            for a in range(1,isqrt(p)+1):
                b=isqrt(p-a*a)
                if b>0 and a*a+b*b==p:
                    out.append((p,max(a,b),min(a,b)));break
        p+=4
    return out

def main():
    primes=pool(18); best=793; rows=[];checked=0;extra=0;freq={}
    for comb in it.combinations(primes,3):
        for flips in it.product((0,1),repeat=3):
            pi=[(b,a) if f else (a,b) for (_,a,b),f in zip(comb,flips)]
            arr=evaluate(pi)
            K=len({tuple(row) for row in arr});checked+=1;freq[K]=freq.get(K,0)+1
            if K<793:extra+=1
            if K<best:
                best=K
                rows=[]
            if K==best and len(rows)<12:rows.append(dict(primes=[p for p,_,_ in comb],pi=pi,K=K))
    for r in rows:
        arr=evaluate(r['pi']); actual=[tuple(row) for row in arr]
        r['maxA']=max(max(np.unique([actual[k] for k in ids],axis=0,return_counts=True)[1]) for ids in edgeidx).item()
        r['maxB']=max(max(np.unique([actual[k] for k in ids],axis=0,return_counts=True)[1]) for ids in edgeidx.T).item()
        assert len({actual[k] for k in edgeidx.flat})==r['K']
    print(json.dumps(dict(primes=primes,formal=793,complete_edges_per_geometry=len(A)*len(B),checked=checked,extra=extra,palette_histogram=freq,best=best,witnesses=rows),indent=2))
if __name__=='__main__': main()
