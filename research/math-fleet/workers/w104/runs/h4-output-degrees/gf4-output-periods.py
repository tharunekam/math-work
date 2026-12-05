"""Exact pure-GF(2) output-ω obstruction periods for previously blind powers."""
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import json
from orbit_certificates import polynomial_gcd,remainder,buckets,multiplicity

BLIND=(5,7,13,73,115,119,145,175,187,215,245,325,329,371,455,545,595,665,805,847)
SQUARE=tuple(sum(((b>>i)&1)<<(2*i) for i in range(8)).to_bytes(2,'little') for b in range(256))

def square(a):
    return int.from_bytes(b''.join(SQUARE[x] for x in a.to_bytes((a.bit_length()+7)//8,'little')),'little')

def quotient(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        k=a.bit_length()-b.bit_length();q |= 1<<k;a ^= b<<k
    assert a==0
    return q

def difference(d):
    a=1;v=d
    while v:
        t=v&-v
        a ^= a<<t
        v -= t
    return a^(1<<d)

def distinct_degree_counts(f):
    rem=f; xp=2; degree=0; counts={}
    while rem!=1:
        degree+=1
        xp=remainder(square(xp),rem)
        g=polynomial_gcd(rem,xp^2)
        if g==1:
            continue
        assert (g.bit_length()-1)%degree==0
        counts[degree]=(g.bit_length()-1)//degree
        while g!=1:
            rem=quotient(rem,g)
            g=polynomial_gcd(rem,g)
        if rem!=1:
            xp=remainder(xp,rem)
    return counts

def unit_at(d,n):
    return gcd(d,pow(2,n,d)-1)==1

def periods(d,counts):
    # h has degree two, so a defect requires a total of more than eight roots.
    unit_degrees=[s for s in counts if unit_at(d,s)]
    large={s for s in unit_degrees if s*counts[s]>8}
    small=[s for s in unit_degrees if s*counts[s]<=8]
    candidates=set(large)
    for size in range(1,len(small)+1):
        for ss in combinations(small,size):
            m=lcm(*ss)
            if unit_at(d,m) and sum(s*c for s,c in counts.items() if m%s==0)>8:
                candidates.add(m)
    return [m for m in sorted(candidates) if not any(m!=k and m%k==0 for k in candidates)]

def run():
    rs=[]
    for d in BLIND:
        delta=difference(d); f=square(delta)^delta^1
        counts=distinct_degree_counts(f)
        assert all(s%2==0 for s in counts)
        pp=periods(d,counts)
        for n in (2,4,6,8,10,12):
            if not unit_at(d,n):
                continue
            inputs=sum(s*c for s,c in counts.items() if n%s==0)
            by=buckets(n,d)
            assert inputs==4*multiplicity(7,by.get(7,[])),(n,d)
            assert (inputs>8)==any(n%m==0 for m in pp),(n,d)
        rs.append(dict(exponent=d,composition_degree=f.bit_length()-1,distinct_irreducible_degree_counts=counts,
                       minimal_even_unit_obstruction_divisors=pp,
                       least_degree_2_mod_4=next((m for m in pp if m%4==2),None)))
    target=Path(__file__).with_name('gf4-output-periods.json')
    target.write_text(json.dumps(rs,indent=2)+'\n')
    print([(a['exponent'],a['minimal_even_unit_obstruction_divisors'][:8]) for a in rs])

if __name__=='__main__':run()
