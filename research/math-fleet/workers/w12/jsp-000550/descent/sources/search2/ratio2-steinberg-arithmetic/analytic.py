"""Upper endpoint for the unconditional explicit-formula class-generator test."""
from collections import Counter
from decimal import Decimal as D, getcontext, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from itertools import count
from math import isqrt
from verify import action_table,records
import json

getcontext().prec=50

def log_up(i):
    return D(i).ln().next_plus()

def log_down(i):
    return D(i).ln().next_minus()

def main():
    threshold=200000
    _,cycle,_,_=action_table()
    rows=records('prime_data.jsonl')
    primes=set(range(2,threshold+1))
    for i in range(2,isqrt(threshold)+1):
        if i in primes:primes.difference_update(range(i*i,threshold+1,i))
    assert len(rows)==len(primes) and {x[0] for x in rows}==primes
    m45=2**64*5**50*509**18
    f36=137866897975685460138806651501894805722581286784099942400000000000000000000000000000000000000
    dims=[45,36];rs=[9,0];discs=[m45,f36];terms=[D(0),D(0)];sc=[D(0),D(0)]
    with localcontext() as ctx:
        ctx.rounding=ROUND_CEILING
        for vals in rows:
            p=vals[0]
            decomp=vals[1:] if len(vals)==3 else cycle[tuple(vals[1])]
            for i,degrees in enumerate(decomp):
                for f,c in Counter(degrees).items():
                    q=p**f;k=q
                    if k>threshold and len(vals)==2:continue
                    lc=4*c*f*log_up(p)/dims[i]
                    while k<=threshold:
                        terms[i]+=lc/(k+1);k*=q
                    if len(vals)==3:
                        for m in range(1,21):sc[i]+=lc/(q**m+1)
                        sc[i]+=lc/(q**20*(q-1))
        # gamma < H_1000-log(1000) < .578; pi < 22/7.
        h=sum((Fraction(1,j) for j in range(1,1001)),Fraction())
        assert D(h.numerator)/D(h.denominator)-log_down(1000)<D('.578')
        arch=[D('.578')+log_up(D(88)/7)+D(rs[i])/dims[i] for i in range(2)]
        maxall=[(terms[i]+arch[i]).quantize(D('.001'),rounding=ROUND_CEILING) for i in range(2)]
        maxs=[(sc[i]+arch[i]).quantize(D('.001'),rounding=ROUND_CEILING) for i in range(2)]
    with localcontext() as ctx:
        ctx.rounding=ROUND_FLOOR
        logr=[(log_down(d)/n).quantize(D('.001'),rounding=ROUND_FLOOR) for d,n in zip(discs,dims)]
    assert all(a<b for a,b in zip(maxall,logr))
    print(json.dumps({'rational_primes_replayed':len(rows),'maximum_prime_power_norm':threshold,'field_degrees':dims,
        'optimistic_upper_including_archimedean_constant':list(map(str,maxall)),
        'S_only_all_prime_powers_upper':list(map(str,maxs)),'log_root_discriminant_lower':list(map(str,logr))},indent=2,sort_keys=True))


if __name__=='__main__':main()
