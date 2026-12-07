"""Exact bounded prime-support checks specialized to even or large exponents."""
from argparse import ArgumentParser
from fractions import Fraction
from math import prod
from pathlib import Path
import hashlib,json
from smooth_frontier import exponent_bounds

PRIMES=[2,3,5,7,11,13,17,19,23,29,31,37]

def check(mode):
    powers=2 if mode=='square' else 3
    caps=exponent_bounds(PRIMES)
    ratio=[max(Fraction(1),Fraction(10**(len(str(p))+1),p**powers)) for p in PRIMES]
    suffix=[Fraction(1)]*(len(PRIMES)+1)
    for i in reversed(range(len(PRIMES))):suffix[i]=ratio[i]*suffix[i+1]
    counts=dict(nodes=0,leaves=0,pruned=0)
    hits=[];empty=0
    def visit(i,n,c,encoding):
        nonlocal empty
        counts['nodes']+=1
        gain=suffix[i]
        if n*gain.denominator >= (c+1)*gain.numerator:
            counts['pruned']+=1;return
        if i==len(PRIMES):
            counts['leaves']+=1
            if n==c and n>=2:hits.append([n,encoding])
            if not encoding:empty+=1
            return
        p=PRIMES[i]
        if mode!='square' or p!=2:visit(i+1,n,c,encoding)
        for e in range(powers,caps[i]+1,2 if mode=='square' else 1):
            B=10**(len(str(p))+len(str(e)))
            visit(i+1,n*p**e,c*B+p*10**len(str(e))+e,encoding+[[p,e]])
    visit(0,1,0,[])
    return dict(mode=mode,prime_support=PRIMES,unconditional_exponent_caps=caps,
                counts=counts,empty_support_leaves=empty,fixed_points=hits,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('mode',choices=['square','cube_full']);ap.add_argument('output');a=ap.parse_args()
    r=check(a.mode);Path(a.output).write_text(json.dumps(r,indent=2)+'\n');print(r)
