"""Automorphisms of the quotient, certified against all block multiplicities."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import lcm
import json
from quotients import derive

def automorphisms(B):
    triple={t:sum(b>>t[0]&b>>t[1]&b>>t[2]&1 for b in B) for t in combinations(range(13),3)}
    sig={}
    for i,j in combinations(range(13),2):
        sig[i,j]=sig[j,i]=tuple(sorted(triple[tuple(sorted((i,j,k)))] for k in range(13) if k!=i and k!=j))
    pts=[tuple(sorted(sig[i,j] for j in range(13) if j!=i)) for i in range(13)]
    choices=[[j for j in range(13) if pts[i]==pts[j]] for i in range(13)]
    target=Counter(B);order=sorted(range(13),key=lambda i:len(choices[i]));mapped=[-1]*13
    def rec(depth,used):
        if depth==13:
            p=tuple(mapped)
            if Counter(sum(1<<p[i] for i in range(13) if b>>i&1) for b in B)==target:yield p
            return
        i=order[depth]
        for j in choices[i]:
            if used>>j&1:continue
            if any(sig[i,u]!=sig[j,mapped[u]] for u in order[:depth]):continue
            if any(triple[tuple(sorted((i,u,v)))]!=triple[tuple(sorted((j,mapped[u],mapped[v])))] for u,v in combinations(order[:depth],2)):continue
            mapped[i]=j
            yield from rec(depth+1,used|1<<j)
    yield from rec(0,0)

def group_order(p):
    rem=set(range(13));lens=[]
    while rem:
        v=next(iter(rem));n=0
        while v in rem:rem.remove(v);n+=1;v=p[v]
        lens.append(n)
    return lcm(*lens)

def conjugacy_generators(G):
    idp=tuple(range(13)); compose=lambda a,b:tuple(a[v] for v in b)
    todo={}
    for p in G:
        if group_order(p) not in [2,3,5,7,11,13]:continue
        q=p;powers=[]
        while q!=idp:powers.append(q);q=compose(p,q)
        todo[min(powers)]=powers
    while todo:
        p=min(todo);powers=todo[p]
        for h in G:
            inv=tuple(h.index(i) for i in range(13))
            todo.pop(min(compose(compose(h,q),inv) for q in powers),None)
        yield p

def main():
    hist=Counter();cand=Counter()
    mats=[[int(t,16) for t in l.split()] for l in Path(__file__).with_name('had28.txt').read_text().splitlines()]
    with open('automorphisms.jsonl','w') as out:
        for i,M in enumerate(mats):
            B=derive(M,0,1,0);G=list(automorphisms(B));reps=list(conjugacy_generators(G))
            hist[len(G)]+=1
            for p in reps:cand[(group_order(p),sum(j==v for j,v in enumerate(p)))]+=1
            out.write(json.dumps(dict(matrix=i,order=len(G),prime_generators=reps),separators=(',',':'))+'\n')
    print(json.dumps(dict(group_orders=sorted(hist.items()),order_fixed_candidates=[[k,f,v] for (k,f),v in sorted(cand.items())])))
if __name__=='__main__':main()
