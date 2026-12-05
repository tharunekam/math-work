"""Verify the ICARM halving chains from their final full-rank character matrix alone."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt,prod
import json
from verify_thirds import add,formal_sum

def char_map(p,rs):
    assert p>2 and all(p%j for j in range(2,isqrt(p)+1)) and len(set(rs))==3
    A=-sum(rs);B=sum(r*s for r,s in combinations(rs,2));squares={}
    for y in range(p):squares.setdefault(y*y%p,[]).append(y)
    points={None}
    for x in range(p):
        points.update((x,y) for y in squares.get(prod(x-e for e in rs)%p,[]))
    doubles={add(P,P,A,B,p) for P in points}
    assert 4*len(doubles)==len(points)
    answer={}
    for P in points:
        if P is None:answer[P]=0;continue
        x,_=P;k=0
        for j,r in enumerate(rs[:2]):
            w=(x-r)%p if x!=r else prod(r-s for s in rs if s!=r)%p
            assert w
            if w not in squares:k|=1<<j
        answer[P]=k
    assert {P for P in points if answer[P]==0}==doubles
    unseen=set(points);cosets=[]
    while unseen:
        T=next(iter(unseen));S={add(T,P,A,B,p) for P in doubles}
        assert len({answer[U] for U in S})==1;unseen-=S;cosets.append(T)
    assert len(cosets)==4 and len({answer[T] for T in cosets})==4
    for T in cosets:
        for U in cosets:assert answer[add(T,U,A,B,p)]==answer[T]^answer[U]
    return answer

def qmod(x,p):return x.numerator*pow(x.denominator,-1,p)%p

def rank(columns):
    piv={}
    for x in columns:
        while x:
            k=x.bit_length()-1
            if k in piv:x^=piv[k]
            else:piv[k]=x;break
    return len(piv)

def main():
    sources={r['id']:r for f in ['general-rank12.json','rank-seven-models.json'] for r in json.load(open(f))}
    records={r['id']:r for f in ['rank12-global2.jsonl','rank7-global2.jsonl','icarm-4307-strong.jsonl'] for r in map(json.loads,open(f))}
    assert sources.keys()==records.keys()
    dist=Counter();totrow=0;totstep=0;ma=0
    for name,r in records.items():
        source=sources[name];e=tuple(map(Q,source['roots']));assert len(set(e))==3 and tuple(map(Q,r['roots']))==e
        A=-sum(e);B=sum(x*y for x,y in combinations(e,2));basis=[tuple(map(Q,U)) for U in source['points']]
        tors=[(e[0],Q(0)),(e[1],Q(0))];n=len(basis)
        assert n==r['ngens'] and all(y*y==prod(x-v for v in e) for x,y in basis)
        for update in r['steps']:
            i=update['basis_index'];mask=update['mask'];H=tuple(map(Q,update['half']));assert 0<=i<n and mask>>i&1 and 0<mask<2**(n+2)
            assert H[1]**2==prod(H[0]-v for v in e)
            assert add(H,H,A,B)==formal_sum([(mask>>j)&1 for j in range(n+2)],basis+tors,A,B)
            basis[i]=H
        assert basis==[tuple(map(Q,U)) for U in r['final_points']]
        cols=[0]*(n+2);patterns={}
        for k,(p,j) in enumerate(r['final_rows']):
            assert j in (0,1)
            if p not in patterns:patterns[p]=char_map(p,tuple(qmod(v,p) for v in e))
            C=patterns[p]
            for s,(x,y) in enumerate(basis+tors):
                P=None if x.denominator%p==0 else (qmod(x,p),qmod(y,p))
                cols[s]|=(C[P]>>j&1)<<k
        assert rank(cols)==n+2 and r['final_nullity']==0 and not r['untreated']
        index=2**len(r['steps']);dist[index]+=1;totstep+=len(r['steps']);totrow+=len(r['final_rows']);ma=max(ma,n)
        if index>1:print(name,n,'generators',index,'exact 2-primary index')
    print('models',len(records),'max generators',ma,'exact halving identities',totstep,'independent character rows',totrow,'index distribution',dict(sorted(dist.items())))
if __name__=='__main__':main()
