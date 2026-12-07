#!/usr/bin/env python3
"""Bounded two-stage, phase-independent exclusion for the 13,967,553,600 experiment."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
import json
from phase48 import prime_factors,order,signature,residual_models,sieve

T=13967553600
H=T//2
LIMIT=4000000

def logarithms(p,e):
    fs=prime_factors(p-1)
    primitive=next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in fs))
    g=pow(primitive,(p-1)//e,p)
    s=isqrt(e)+1
    table={pow(g,j,p):j for j in range(s)}
    step=pow(pow(g,s,p),-1,p)
    def log(v):
        for i in range(s+1):
            if v in table:
                return (s*i+table[v])%e
            v=v*step%p
        raise AssertionError("missing logarithm")
    return log(2),log(3)

def simultaneous_index(rows):
    # Columns (A,C),(0,B) span the current common kernel.
    A,C,B=1,0,1
    for a,b,e in rows:
        alpha=a*A+b*C
        beta=b*B
        d=gcd(beta,e)
        t=gcd(alpha,d)
        step,width=d//t,e//d
        slope=(-alpha*step//d*pow(beta//d,-1,width))%width if width!=1 else 0
        A,C,B=A*step,(C*step+B*slope)%(B*width),B*width
    return A*B

def best_direction_weight(buckets):
    # Possible minima 0,1/2,1 in each of three directions are all valid dual witnesses.
    totals=[(max(z),sum(z)) if z else (F(),F()) for z in buckets]
    best=None
    for scaled in product(range(3),repeat=3):
        if sum(scaled)<2:
            continue
        value=F()
        for j,(high,total) in enumerate(totals):
            t=F(scaled[j],2)
            value+=2*(t*high+max(t,1-t)*(total-high))
        if best is None or value<best: best=value
    return best

def main():
    primes=[p for p in sieve(LIMIT) if pow(2,T,p)==pow(3,T,p)==1]
    orders={p:lcm(order(2,p),order(3,p)) for p in primes}
    keys={p:signature(p,e) for p,e in orders.items()}
    models=residual_models(keys)
    old=[p for p in primes if H%orders[p]==0 and p not in (5,7,13,17,97)]
    fresh=[p for p in primes if H%orders[p]!=0]
    by_dir=[[],[],[]]
    for p in fresh:
        e=orders[p]; a,b=logarithms(p,e)
        direction=2 if b%2==0 else (0 if a%2==0 else 1)
        by_dir[direction].append((a,b,e))
    pair=sum((F(2,simultaneous_index(x)) for D in by_dir for x in combinations(D,2)),F())
    triple=sum((F(4,simultaneous_index(x)) for x in product(*by_dir)),F())
    cap=pair+triple
    assert cap==F(539963009167403,2709618799567680000)
    # Use exact per-model caps. Group old fibers by their modulo-48 signatures
    # before evaluating the model-dependent tests, preserving their per-slope maximum.
    masks=[q for q in prime_factors(T) if q>=5]
    by_mask={}
    for n in range(len(masks)+1):
        for mask in combinations(masks,n):
            weights={}
            for p in old:
                e=orders[p]; w=F(1,e)
                for q in mask:
                    if e%q==0:
                        w*=F(q*q,q*q-1) if (p-1)//e%q==0 else F(q,q+1)
                if p!=23 and e%11: w*=F(11,12) if 11 in mask else F(10,11)
                weights[p]=w
            by_mask[mask]=weights
    signs={p:(2 if pow(3,H//2,p)==1 else (0 if pow(2,H//2,p)==1 else 1))
           for p in old if (H//2)%orders[p]!=0}
    # Precompute dual choices into linear coefficients after selecting a minimum-weight
    # representative in each direction for each fixed mask and model.
    best={mask:None for mask in by_mask}
    for phases,pts in models:
        caps={}
        for key in {keys[p] for p in old}:
            d,a,b=key; counts=[0]*d
            for k,l in pts: counts[(a*k+b*l)%d]+=1
            caps[key]=F(d*max(counts),len(pts))
        for mask,weights in by_mask.items():
            base=F(); buckets=[[],[],[]]
            for p,w in weights.items():
                v=w*caps[keys[p]]
                if p in signs: buckets[signs[p]].append(v)
                else: base+=v
            mass=F(len(pts),48**2)*prod((F(q*q-1,q*q) for q in mask),start=F(1))
            weighted=base+best_direction_weight(buckets)
            direct=base+sum(map(sum,buckets))
            holes=mass*max(F(0),1-direct,(1-weighted)/4)
            if best[mask] is None or holes<best[mask][0]:
                best[mask]=holes,phases
    succeeded=[m for m,(v,p) in best.items() if v>cap]
    assert set(succeeded)=={m for m in best if 5 in m or 7 in m}
    example=best[7,][0]
    print(json.dumps({"period":T,"prime_bound":LIMIT,"prime_count":len(primes),
                      "fresh_by_slope":[len(x) for x in by_dir],"pair_bound":str(pair),
                      "triple_bound":str(triple),"fresh_capacity":str(cap),
                      "excluded_masks":len(succeeded),"mask_count":len(best),
                      "seventh_coarse_hole_lower":str(example),
                      "seventh_full_point_hole_lower":str((example-cap)/4),
                      "mask_results":{",".join(map(str,m)) or "none":str(v)
                                      for m,(v,p) in best.items()}},indent=2))
if __name__=="__main__": main()
