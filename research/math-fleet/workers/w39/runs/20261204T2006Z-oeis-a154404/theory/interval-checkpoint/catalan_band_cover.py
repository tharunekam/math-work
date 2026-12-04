"""Test the dyadic prime-sharing idea on the finite joint-wheel cells."""

import json
from collections import defaultdict
from math import gcd
from pathlib import Path

from finite_pair_wheel import prime_list
from first_joint_wheel import profile


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    report,fib,cats,cells=profile()
    modulus=int(report["modulus"])
    t_cap=len(cats)
    max_primes=prime_list(2*t_cap)
    a=2
    rows=[]
    while a<=t_cap:
        b=min(t_cap,3*a//2)
        indexed={i for i,j in cells if a<=j+1<=b}
        primes=[q for q in max_primes if b+1<q<=2*a and modulus%q]
        full=set(indexed)
        masks={}
        for q in primes:
            by_r=defaultdict(set)
            for i in indexed:
                by_r[fib[i]%q].add(i)
            masks[q]=dict(by_r)
        capacity=sum(max(map(len,v.values()),default=0) for v in masks.values())
        common_divisor = gcd(*cats[a-1:b])
        # Every prime dividing all C_t in the block divides C_a and hence (2a)!.
        common_primes = [q for q in max_primes if q <= 2*a and
                         common_divisor % q == 0 and modulus % q]
        assert set(primes) <= set(common_primes)
        all_capacity = 0
        for q in common_primes:
            sizes = defaultdict(int)
            for i in indexed:
                sizes[fib[i] % q] += 1
            all_capacity += max(sizes.values(), default=0)
        chosen={}
        # If this succeeds it is a constructive cover; failure alone is inconclusive.
        while full:
            next_hit=max(((len(full & group),q,r,group) for q, opts in masks.items()
                          for r,group in opts.items() if q not in chosen),
                         key=lambda value:value[0],default=None)
            if not next_hit or next_hit[0]==0:break
            _,q,r,group=next_hit
            chosen[q]=r
            full.difference_update(group)
        rows.append({"first_t":a,"last_t":b,"shared_prime_interval_exclusive_low":b+1,
                     "shared_prime_interval_inclusive_high":2*a,"new_primes":len(primes),
                     "active_Fibonacci_indices":len(indexed),"sum_individual_maximum_covered":capacity,
                     "all_fresh_primes_dividing_every_Catalan_in_block":common_primes,
                     "capacity_all_common_primes":all_capacity,
                     "unavoidable_uncovered_using_all_common_primes":max(0, len(indexed)-all_capacity),
                     "unavoidable_uncovered_by_capacity":max(0,len(indexed)-capacity),
                     "uncovered_under_greedy_assignment":len(full)})
        a=b+1
    (here/"catalan-band-first-height.json").write_text(json.dumps(rows,indent=2)+"\n")
    for row in rows:print(row)
