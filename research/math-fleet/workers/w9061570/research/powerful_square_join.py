"""Classify all odd powerful fixed points by an exact rational prefix/suffix join."""
from collections import defaultdict
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import argparse
import json
from powerful_width import is_prime, place, best_ratio

def main():
    p=argparse.ArgumentParser()
    p.add_argument('case',choices=['odd','even-four','even-two']);p.add_argument('--min-prime',type=int,default=41);p.add_argument('--max-prime',type=int,default=97);args=p.parse_args()
    a={'odd':3,'even-four':4,'even-two':2}[args.case]
    limit={3:463,4:207,2:args.max_prime}[a]
    small=([3]if a==3 else [2,3])+[7,11,13,17,19,23,29,31]
    primes=[p for p in range(37,limit+1)if is_prime(p)]
    greatest=[q for q in primes if q>=args.min_prime]
    sq=lambda p:Q(10*place(p),p*p)
    terminal=lambda p:Q(10*place(p),p**a)
    gain=prod(max(Q(1),sq(p))for p in small)*Q(4 if a==3 else 3,10)
    assert gain<(9945 if a==3 else 186454)
    if a in (3,4):assert max(terminal(q)*gain for q in greatest)<145
    bound=1/max(terminal(q)for q in greatest)
    remaining=[prod(max(Q(1),sq(p))for p in small[i:])for i in range(len(small)+1)]
    left=[]
    def left_config(i,N,C):
        if (C+1)*remaining[i]<=N*bound:return
        if i==len(small):
            if a==3 or N%2==0:left.append((N,C))
            return
        p=small[i]
        left_config(i+1,N,C)
        power=p
        for e in range(2,100):
            power*=p
            t=place(p)*place(e);v=p*place(e)+e
            if e>=10 and (C*t+v+1)*remaining[i+1]<=N*power*bound:break
            left_config(i+1,N*power,C*t+v)
    left_config(0,1,0)
    by_width={}
    def prefix_map(w):
        if w not in by_width:
            mod=10**w;h=defaultdict(list)
            for n,c in left:h[n%mod].append((n,c))
            by_width[w]=h
        return by_width[w]
    records=[];solutions=[]
    for q in greatest:
        options=sorted((1/sq(p),p)for p in primes if p<q);used=[]
        counts=[0,0,0]
        def tail(i,budget):
            pairs=sorted(used)+[(q,a)];R=1;D=1;C=0
            for p,e in pairs:
                w=place(p)*place(e);R*=p**e;C=C*w+p*place(e)+e;D*=w
            assert R%2 and R%5 and C<D
            counts[0]+=1
            coarse=min(len(str(D))-1,7);m=10**coarse
            residue=(C*pow(R,-1,m))%m
            for n,c in prefix_map(coarse).get(residue,()):
                counts[1]+=1
                if (n*R-C)%D:continue
                counts[2]+=1
                if n*R==c*D+C:solutions.append([n,R,c,C,q,pairs])
            for j in range(i,len(options)):
                cost,p=options[j]
                if cost>budget:break
                for e in range(2,100):
                    adjusted=cost*Q(10*p**(e-2),place(e))
                    if adjusted<budget:
                        used.append((p,e));tail(j+1,budget/adjusted);used.pop()
                    elif e>=10:break
        tail(0,gain*terminal(q))
        records.append([q,*counts]);print(q,*counts,flush=True)
    data=dict(case=args.case,terminal_exponent=a,positive_prefix_primes=small,possible_maximal_primes=greatest,
        prefix_configurations=len(left),suffix_configurations=sum(x[1]for x in records),
        coarse_joins=sum(x[2]for x in records),full_width_joins=sum(x[3]for x in records),
        exact_fixed_points=solutions,per_terminal_prime=records)
    Path(args.case+(f'-{args.min_prime}-{args.max_prime}' if a==2 else '')+'-powerful-classification.json').write_text(json.dumps(data,indent=2)+'\n')
    print({k:v for k,v in data.items()if k not in ['per_terminal_prime','possible_maximal_primes']})
if __name__=='__main__':main()
