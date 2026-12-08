"""Exact certificate that 26407 and 53791 are mutually exclusive and cannot both be absent."""
from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json
core=(3,5,7,13,127,163,1303,3301,3361,8191)
anchors=(1303,3301,3361,8191)
forbidden=(3,5,7,13)
left,right=26407,53791
scale=10**12
small=(41983,131071,166783,541363,671743,524221,1048573,2096893)
mid=(262111,524287,1048447)
def coeff(p):
    return 34 if p in small else 49 if p in mid else 64
def upper(n,d):
    return (n+d-1)//d

# For p+1=k*q, p−1≥k*(q−1). It suffices that k*(coeff(q)−32)≥coeff(p).
# k≥2 is even, and no outside parent can have a +1 divisible by a forbidden supplier.
edge_rows=[]
for q in small:
    for k in range(2,32,2):
        p=k*q-1
        block=next((a for a in forbidden if k%a==0),None)
        if block:
            assert (p+1)%block==0
            edge_rows.append([q,k,p,0,block])
        else:
            divisor=next(d for d in range(2,isqrt(p)+1) if p%d==0)
            assert 1<divisor<p and p%divisor==0
            edge_rows.append([q,k,p,divisor,0])
    assert (coeff(q)-32)*32 >= 64
for q in mid:
    assert coeff(2*q-1) <= 2*(coeff(q)-32)
    assert 4*(coeff(q)-32)>=64
assert 2*(64-32)>=64

# Every outside leaf has p+1 = 2^a 41^b t for t the product of a subset of the four
# unsaturated primal factors. Overcount every integer without a recorded proper divisor.
# No primality test, heuristic or floating-point number affects the bounds.
factors=[prod(c) for r in range(5) for c in combinations(anchors,r)]
sieve=[i for i in range(2,2001) if all(i%a for a in range(2,isqrt(i)+1))]
rows=[];roundsum=0;kept=0
for t in factors:
    block=[]
    for a in range(1,26):
        for b in range(5):
            p=(2**a)*(41**b)*t-1
            d=next((u for u in sieve if u<p and p%u==0),0)
            if d:assert 1<d<p and p%d==0
            block.append(d)
            if p<=18128 or p in (left,right) or d:continue
            kept+=1
            roundsum+=scale*coeff(p)//(32*(p-1))+1
    rows.append(block)
assert kept==179 and roundsum==54214059
# In either infinite tail p−1≥(p+1)/2, so each normalized budget ≤4/(2^a 41^b t).
# Geometric sums are taken over a>25 or b>4, allowing their intersection twice.
tail=sum(F(4,t)*(F(41,40*2**25)+F(1,40*41**4)) for t in factors)
tail_units=upper(tail.numerator*scale,tail.denominator)
accounted=F(roundsum+tail_units,scale)
core_ratio=prod(F(q+1,q) for q in core)
special=F(2**64+1,2**64)**2
assert special*core_ratio/(1-accounted)<2
assert core_ratio*F(left+1,left)*F(right+1,right)>2
required=1-special*core_ratio/2
def pair(x):return [str(x.numerator),str(x.denominator)]
proof={'scope':'Arithmetic certificate for exclusive_alternative under its stated ordinary-support, leaf and Euler-balance hypotheses. A finite exponent bound remains open.','core':core,'free_anchors':anchors,'low_cutoff':18128,'alternatives':[left,right],'cost_denominator':32,'strong_rows':small,'medium_rows':mid,'edge_rows':[list(t) for t in edge_rows],'grid_anchor_products':factors,'finite_exponent_box':[[1,25],[0,4]],'composite_witnesses':rows,'kept':kept,'scale':scale,'finite_upper_units':roundsum,'tail_exact':pair(tail),'tail_upper_units':tail_units,'permitted_total_upper':pair(accounted),'necessary_mass_lower':pair(required),'both_present_known_euler_product':pair(core_ratio*F(left+1,left)*F(right+1,right)),'both_absent_euler_ceiling':pair(special*core_ratio/(1-accounted))}
Path(__file__).with_name('interval-alternative.json').write_text(json.dumps(proof,separators=(',',':'))+'\n')
print(f'finite={roundsum}/{scale} ({kept} admitted), tail≤{tail_units}/{scale}, total≤{roundsum+tail_units}/{scale}, required>{int(required*scale)}/{scale}; both-included product>2')
