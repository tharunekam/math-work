"""Exercise the actual assembled instructions against independent exhaustive Hamiltonian optima."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from fractions import Fraction
from pathlib import Path
from random import Random
import argparse
import json
import sys
sys.dont_write_bytecode=True
from assemble_program import code, resolve

PROGRAMS = {t:[resolve(ins,int(t)) for ins in code] for t in (False,True)}

@lru_cache(maxsize=32)
def orders(n):
    return list(permutations(range(n)))

def exact_endpoints(matrix):
    n=len(matrix)
    best=None
    answers=set()
    for seq in orders(n):
        cost=sum(matrix[i][j] for i,j in zip(seq,seq[1:]))
        if best is None or cost<best:
            best=cost
            answers={(seq[0],seq[-1])}
        elif cost==best:answers.add((seq[0],seq[-1]))
    return sorted(answers)

def run(matrix,tour,oracle,trace=False):
    n=len(matrix);nr=defaultdict(int,{0:n});rr=defaultdict(int);query=defaultdict(int)
    prog=PROGRAMS[tour];pc=ticks=0;calls=[]
    while pc<len(prog):
        op,*arg=prog[pc];pc+=1;ticks+=1
        if ticks>(n+1)**9:raise ValueError(('fuel',n,tour))
        if op=='nset':a,b=arg;nr[a]=b
        elif op=='nplus':a,b,c=arg;nr[a]=nr[b]+nr[c]
        elif op=='nminus':a,b,c=arg;nr[a]=max(0,nr[b]-nr[c])
        elif op=='nload':a,b=arg;nr[a]=nr[nr[b]]
        elif op=='nstore':a,b=arg;nr[nr[a]]=nr[b]
        elif op=='rconst':a,b=arg;rr[a]=b
        elif op=='rplus':a,b,c=arg;rr[a]=rr[b]+rr[c]
        elif op=='rminus':a,b,c=arg;rr[a]=rr[b]-rr[c]
        elif op=='rtimes':a,b,c=arg;rr[a]=rr[b]*rr[c]
        elif op=='readWeight':
            a,b,c=arg;i,j=sorted((nr[b],nr[c]));rr[a]=matrix[i][j] if j<n else 0
        elif op=='queryEntry':a,b,c=arg;query[nr[a],nr[b]]=rr[c]
        elif op=='branchN':a,b,c,d=arg;pc=c if nr[a]<=nr[b] else d
        elif op=='ask':
            a,b,c=arg;m=min(nr[a],(n+1)**9);Q=tuple(tuple(query[min(i,j),max(i,j)] for j in range(m)) for i in range(m))
            pair=oracle(Q,len(calls));nr[b],nr[c]=pair;calls.append(pair)
        else:raise ValueError(op)
    found=tuple(nr[i] for i in range(n));assert sorted(found)==list(range(n)),(n,tour,found)
    return found,ticks,calls

def weight(seq,m,tour):
    cost=sum(m[min(i,j)][max(i,j)] for i,j in zip(seq,seq[1:]))
    return cost+(m[min(seq[-1],seq[0])][max(seq[-1],seq[0])] if tour else 0)

def verify(m,tour,policy):
    optimum=min(weight(s,m,tour) for s in orders(len(m)))
    def oracle(mat,depth):
        answers=exact_endpoints(mat)
        return answers[policy(depth,len(answers))]
    out,ticks,_=run(m,tour,oracle)
    assert weight(out,m,tour)==optimum,(m,tour,out,optimum)
    return ticks

def from_edges(n,edges):
    m=[[0]*n for _ in range(n)]
    for (i,j),v in zip(((i,j) for i in range(n) for j in range(i+1,n)),edges):
        m[i][j]=m[j][i]=v
    return m

def audit(full):
    rng=Random(515627);cases=tests=0;maximum=0
    for n in [3,4,5]:
        def sets():
            if n<5 or full: yield from product((-1,1),repeat=n*(n-1)//2)
            else:
                for _ in range(60):yield [rng.choice((-1,1)) for _ in range(n*(n-1)//2)]
        for edges in sets():
            matrix=from_edges(n,edges);cases+=1
            for tour in [False,True]:
                for choose in [lambda i,k:0, lambda i,k:k-1, lambda i,k:rng.randrange(k)]:
                    maximum=max(maximum,verify(matrix,tour,choose));tests+=1
    for n,count in [(6,12),(7,4),(8,1)]:
        for _ in range(count):
            denom=rng.randint(2,10)
            matrix=from_edges(n,[Fraction(rng.randrange(-7,8),denom) for _ in range(n*(n-1)//2)]);cases+=1
            for tour in [False,True]:maximum=max(maximum,verify(matrix,tour,lambda i,k:rng.randrange(k)));tests+=1
    high={}
    for n in [31,32,33,35]:
        matrix=from_edges(n,[0]*(n*(n-1)//2));times=[]
        def zeros(q,depth):
            if depth==0:return (len(q)-1,0)
            pin=max(range(len(q)),key=lambda i:q[i][i]);other=next(i for i in reversed(range(len(q))) if i!=pin)
            return (pin,other) if depth%2 else (other,pin)
        for tour in [False,True]:
            seq,ticks,calls=run(matrix,tour,zeros);assert len(calls)==n-1-int(tour) and weight(seq,matrix,tour)==0;times.append(ticks)
        high[n]=times
    return {'instructions':len(code),'exhaustive_complete_orders':[3,4,5] if full else [3,4],'distinct_weighted_graphs':cases,'exhaustive_optimum_comparisons':tests,'tie_policies':['first','last','seeded arbitrary'],'largest_small_case_ticks':maximum,'large_output_copy_boundary_ticks':high,'checker':'Independent exact brute-force minimum over all permutations; tests do not establish the universal Lean theorem.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');args=p.parse_args();r=audit(args.full)
    out=Path(__file__).with_name('program-replay.json');out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
