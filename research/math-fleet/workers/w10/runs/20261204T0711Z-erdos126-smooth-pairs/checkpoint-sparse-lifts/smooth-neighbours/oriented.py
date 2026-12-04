"""Exact clique search on positive smooth-neighbour ratios and their inverses."""
from pathlib import Path
from math import prod,lcm,gcd
import json,hashlib,sys
here=Path(__file__).resolve().parent
primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def search(y,mixed=False):
    seed_path=here/f'seed-{y}.txt'
    xs=[tuple(map(int,l.split()))for l in seed_path.read_text().splitlines()]
    if mixed:
        xs+= [tuple(map(int,l.split()))for l in (here/f'balanced-{y}.txt').read_text().splitlines()]
    assert len(set(xs))==len(xs) and all(a>b and gcd(a,b)==1 for a,b in xs)
    P=prod(p for p in primes if p<=y)
    exponent=(2*10**20+1).bit_length();multiple=P**exponent
    smooth=lambda n:multiple%n==0
    assert all(smooth(a)and smooth(b)and smooth(a+b)for a,b in xs)
    n=len(xs)*2;nb=[0]*n;edge=[0,0]
    for i,(a,b)in enumerate(xs):
        for j in range(i+1):
            c,d=xs[j]
            if i!=j and smooth(a*d+b*c):
                edge[0]+=1
                for t in [0,1]:
                    s=2*i+t;u=2*j+t;nb[s]|=1<<u;nb[u]|=1<<s
            if smooth(a*c+b*d):
                edge[1]+=1
                for t in([0]if i==j else[0,1]):
                    s=2*i+t;u=2*j+(1-t);nb[s]|=1<<u;nb[u]|=1<<s
    best=[];nodes=0
    def rec(cand,cur):
        nonlocal best,nodes
        nodes+=1
        if len(cur)>len(best):best=cur[:]
        if len(cur)+cand.bit_count()<=len(best):return
        rem=cand;order=[];colors=[];color=0
        while rem:
            color+=1;allowed=rem
            while allowed:
                b=allowed&-allowed;i=b.bit_length()-1
                order.append(i);colors.append(color)
                rem^=b;allowed&=~(b|nb[i])
        for s,c in zip(reversed(order),reversed(colors)):
            if len(cur)+c<=len(best):return
            rec(cand&nb[s],cur+[s]);cand&=~(1<<s)
    rec((1<<n)-1,[])
    chosen=[(1,1)]+[xs[k//2]if k%2==0 else xs[k//2][::-1]for k in best]
    scale=lcm(*(b for a,b in chosen))
    A=sorted({a*(scale//b)for a,b in chosen});assert len(A)==len(chosen)
    supp=set()
    for i,a in enumerate(A):
        for b in A[:i]:
            x=a+b
            for p in primes:
                if p>y:break
                if x%p==0:supp.add(p)
                while x%p==0:x//=p
            assert x==1
    out=dict(y=y,height=10**10,tall_numerator_lower_exclusive=y**3,tall_smaller_summand_max=y,balanced_seed_sha256=hashlib.sha256((here/f'balanced-{y}.txt').read_bytes()).hexdigest() if mixed else None,seed_ratios=len(xs),orientation_vertices=n,base_pair_edges=dict(same=edge[0],opposite=edge[1]),clique_search_nodes=nodes,max_positive_with_one=len(A),rational_witness=chosen,scale=scale,positive_integer_witness=A,actual_sum_prime_support=sorted(supp),base_pool='tall-plus-balanced' if mixed else 'tall',seed_sha256=hashlib.sha256(seed_path.read_bytes()).hexdigest())
    (here/f'{"mixed" if mixed else "checked"}-{y}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(y,len(xs),edge,'max+',len(A),'nodes',nodes,flush=True)
if __name__=='__main__':
    for y in map(int,sys.argv[1:]):search(y)
