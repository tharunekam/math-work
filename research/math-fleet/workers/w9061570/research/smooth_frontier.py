"""Complete fixed-point check when all prime factors belong to a bounded initial segment."""
from math import prod
import argparse
import json
from meet_factors import PRIMES, search

def lower_ratio(primes):
    return prod(primes), sum(len(str(p))+1 for p in primes)

def exponent_bounds(primes):
    bounds=[]
    for p in primes:
        num, width=lower_ratio([q for q in primes if q!=p])
        cap=10**(width+len(str(p))+1)
        e=1
        while p**e*num < cap*e:
            e+=1
        bounds.append(e-1)
    return bounds

def feasible(block, outer, bounds):
    rem=[lower_ratio(block[i:]+outer) for i in range(len(block)+1)]
    options=[]
    for p in block:
        opts=[(1,0,0)]
        for e in range(1,bounds[p]+1):
            b=str(p)+str(e)
            opts.append((p**e,int(b),len(b)))
        options.append(opts)
    out=[]
    def visit(i,n,c,d):
        num,width=rem[i]
        if n*num>=10**(d+width):
            return
        if i==len(block):
            out.append((n,c,d));return
        for power,b,w in options[i]:
            visit(i+1,n*power,c*10**w+b,d+w)
    visit(0,1,0,0)
    return out

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--last',type=int,required=True);parser.add_argument('--split',type=int,required=True)
    a=parser.parse_args();ps=[p for p in PRIMES if p<=a.last];assert ps[-1]==a.last and 3<=a.split<len(ps)
    caps=exponent_bounds(ps);bounds=dict(zip(ps,caps));left=feasible(ps[:a.split],ps[a.split:],bounds);right=feasible(ps[a.split:],ps[:a.split],bounds)
    hits,count=search(left,right)
    print(json.dumps({'all_primes_through':ps[-1],'prime_support':ps,'rigorous_exponent_caps':caps,'split':a.split,'raw_exponent_box':prod(e+1 for e in caps)-1,'surviving_prefixes':len(left),'surviving_suffixes':len(right),'nonempty_suffix_residue_matches':count,'fixed_points':hits},sort_keys=True))
if __name__=='__main__':main()
