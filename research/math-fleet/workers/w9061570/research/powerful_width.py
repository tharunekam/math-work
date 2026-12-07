"""Exact rational relaxation bounding every powerful fixed point, at any size."""
from fractions import Fraction as Q
from math import prod,isqrt
from pathlib import Path
import json

def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def decade_primes(w, bound, count):
    a=2 if w==1 else 10**(w-1)+1
    res=[]
    while a<10**w and a<=bound and len(res)<count:
        if is_prime(a):res.append(a)
        a+=1 if a==2 else 2
    return res

def place(p):return 10**len(str(p))
def best_ratio(p):return Q(10*place(p),p*p)

def main():
    small=[p for p in range(2,1000)if is_prime(p)]
    pos=[p for p in small if best_ratio(p)>1]
    excess=prod(map(best_ratio,pos))
    # p >= 1000 has p^2 / (10 D(p)) >= p/100 >= 10.
    cheapest=sorted((1/best_ratio(p),p)for p in small if best_ratio(p)<1)
    cost=Q(1);picked=[]
    for a,p in cheapest:
        assert a<10
        if cost*a>=excess:break
        cost*=a;picked.append(p)
    next_cost=[p,str(a)]
    size=len(pos)+len(picked)
    assert len(set(pos+picked))==size
    # All-powerful fixed sets have first p=2 (first digit loss <=.3), or
    # they skip the gain at 2 (factor 25). This bounds every nonsmall prime.
    lead=excess*Q(3,10)
    maxwidth=len(str((100*lead).numerator//(100*lead).denominator))
    lim=isqrt((10**(maxwidth+1)*lead).numerator//(10**(maxwidth+1)*lead).denominator)
    assert lim>=max(pos) and 2**98>100*excess
    # Within each decade many-digit exponents should receive the smallest
    # primes. Downward substitutions never decrease either possible ratio.
    compact=[p for w in range(1,maxwidth+1)for p in decade_primes(w,lim,size)]
    frontier={0:(Q(1),[])}
    for p in compact:
        old=list(frontier.items())
        for width,(ratio,choice) in old:
            for e in (2,10):
                w=width+len(str(p))+len(str(e))
                amp=(p*place(e)+e+1)if not choice else place(p)*place(e)
                v=ratio*Q(amp,p**e)
                if p>=31 and v<=1:continue
                if w not in frontier or v>frontier[w][0]:
                    frontier[w]=(v,choice+[(p,e)])
    possible={w:r for w,(r,_)in frontier.items()if w and r>1}
    W=max(possible)
    out={'positive_slope_primes':pos,'full_budget':str(excess),'first_block_budget':str(lead),
         'smallest_cost_primes':picked,'next_exact_cost':next_cost,'support_count_at_most':size,
         'greatest_prime_at_most':lim,'repeated_prime_digits_at_most':maxwidth,
         'all_exponents_at_most':99,'compressed_primes_tested':len(compact),
         'maximum_total_decimal_width':W,'witness_for_relaxation':frontier[W][1],
         'exact_upper_ratio_at_maximum':str(frontier[W][0])}
    Path('powerful-width-bound.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':main()
