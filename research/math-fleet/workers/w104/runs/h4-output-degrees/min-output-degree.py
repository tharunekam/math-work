"""Least conjugacy degree needed for a defective fibre at a permutation degree."""
from pathlib import Path
from itertools import combinations
from math import lcm
import json,runpy
from orbit_certificates import irreducibles
work=Path(__file__).resolve().parent
w=runpy.run_path(str(work/'gf4-output-periods.py'))
BLIND=w['BLIND']; difference=w['difference']; ddf=w['distinct_degree_counts']; unit_at=w['unit_at']

def product(a,b):
    t=0
    while b:
        bit=b&-b
        t ^= a << (bit.bit_length()-1)
        b -= bit
    return t

def composition(h,d):
    k=0
    for bit in bin(h)[2:]:
        k=product(k,d)^int(bit)
    return k

def events(d,r,counts):
    assert all(s%r==0 for s in counts)
    eligible=[s for s in counts if unit_at(d,lcm(2,s))]
    large={lcm(2,s) for s in eligible if s*counts[s]>4*r}
    small=[s for s in eligible if s*counts[s]<=4*r]
    result=set(large)
    for j in range(1,len(small)+1):
        for group in combinations(small,j):
            n=lcm(2,*group)
            if unit_at(d,n) and sum(s*c for s,c in counts.items() if n%s==0)>4*r:
                result.add(n)
    return [n for n in sorted(result) if not any(m!=n and n%m==0 for m in result)]

# The exact r=1 and r=2 censuses are already recorded separately.
old=json.loads((work/'gf4-output-periods.json').read_text())
out=[]
for z in old:
    d=z['exponent']
    row=dict(exponent=d)
    if d==5:
        row.update(global_gold=True)
    elif z['minimal_even_unit_obstruction_divisors']:
        row.update(minimum_output_degree=2,witness_polynomial='0x7',
                   witness_degree=z['minimal_even_unit_obstruction_divisors'][0])
    else:
        checked=[]
        for r in (3,4,5,6):
            if not unit_at(d,lcm(2,r)):
                checked.append(dict(degree=r,unit_impossible=True));continue
            missed=[]
            for h in irreducibles(r):
                counts=ddf(composition(h,difference(d)))
                ev=events(d,r,counts)
                if ev:
                    row.update(minimum_output_degree=r,witness_polynomial=hex(h),
                               witness_degree=ev[0],minimal_divisors=ev,
                               witness_degree_counts=counts)
                    break
                missed.append(hex(h))
            if 'minimum_output_degree' in row:
                break
            checked.append(dict(degree=r,all_polynomials_miss=missed))
        row['lower_degree_checks']=checked
    out.append(row)
    (work/'min-output-degree.json').write_text(json.dumps(out,indent=2)+'\n')
    print(d,row.get('minimum_output_degree'),row.get('witness_degree'),flush=True)
