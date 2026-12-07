"""Complete every positive terminal matrix on at most twenty-one vertices.

An added edge between two named ordinary vertices would make both have
degree at least four, contradicting independence. The two marks already
have degree two. Every additional vertex has exactly three neighbors:
there are at most two additional vertices and a named neighbor then has
degree at least four. These facts leave only explicit pairs of 2- or
3-subsets of the named vertices.
"""
from itertools import combinations,product
from collections import Counter
import json,sys
from pathlib import Path

def bits(x):
    return [i for i in range(x.bit_length()) if (x>>i)&1]

def has_cycle(rows,k):
    def rec(first,at,used,size):
        if size==k:
            return bool(rows[at] & (1<<first))
        follow=rows[at] & ~used & ~((1<<(first+1))-1)
        return any(rec(first,y,used|(1<<y),size+1) for y in bits(follow))
    return any(rec(i,i,1<<i,1) for i in range(len(rows)-k+1))

def edge(rows,x,y):
    rows[x]|=1<<y
    rows[y]|=1<<x

def run(rows):
    n=len(rows)
    assert all(r.bit_count() >= (2 if i<2 else 3) for i,r in enumerate(rows))
    assert rows[0].bit_count()==2 and rows[1].bit_count()==2 and not rows[0]&2
    assert not has_cycle(rows,4) and not has_cycle(rows,8)
    degrees=[r.bit_count() for r in rows]
    high=sum(1<<i for i,d in enumerate(degrees) if d>=4)
    assert not any(rows[i]&(high|3) for i in bits(high))
    possible=[i for i in range(2,n) if not rows[i]&(high|3)]
    accepted=[]
    counts=Counter()
    for extra in range(22-n):
        for joined in ([False,True] if extra==2 else [False]):
            options=list(combinations(possible,2 if joined else 3))
            for choices in product(options,repeat=extra):
                # Every new vertex is interchangeable with the other one.
                if extra==2 and choices[0]>choices[1]:continue
                candidate=[*rows,*([0]*extra)]
                if joined: edge(candidate,n,n+1)
                for i,neighbors in enumerate(choices,n):
                    for j in neighbors:edge(candidate,i,j)
                counts['examined']+=1
                heavy=sum(1<<i for i,r in enumerate(candidate) if r.bit_count()>=4)
                if any(candidate[i]&(heavy|3) for i in bits(heavy)):continue
                counts['allowed_degrees']+=1
                if has_cycle(candidate,4):continue
                counts['square_free']+=1
                if has_cycle(candidate,8):continue
                counts['octagon_free']+=1
                accepted.append(candidate)
    return dict(order=n,eligible_named=len(possible),counts=counts,matrices=accepted)

if __name__=='__main__':
    inp=json.loads(Path(sys.argv[1]).read_bytes())
    results=[run(r['rows']) for r in inp['groups']]
    Path(sys.argv[2]).write_text(json.dumps(results,separators=(',',':'))+'\n')
    for i,r in enumerate(results):print(i,r['order'],r['eligible_named'],r['counts'],flush=True)
