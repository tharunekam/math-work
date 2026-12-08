"""Independently check the ordinary-prime support closure and period witnesses."""
from pathlib import Path
from math import prod,isqrt
from functools import cache
from hashlib import sha256
import json
P=Path(__file__).parent
def get(f):return json.loads((P/f).read_text())
data=get('source-certificate.json')
limit=data['cutoff']
anchors={1303,3301,3361,8191}
ordinary={3,5,7,13,127,163}|anchors
rows={p:(m,qs,w) for p,m,qs,w in data['prime_candidates']}
excluded={x for x,c in get('exponent_rows.json')}|{x for x,c in get('extended_rows.json')}|{3,5,7}
@cache
def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

# Enumerate allowed successor factorizations by multiplying each simple factor at
# most once. Two and 41 have unrestricted multiplicity, with at least one two.
forms={2};front=[2]
while front:
    k=front.pop()
    for a in (2,41):
        v=a*k
        if v<=limit+1 and v not in forms:
            forms.add(v);front.append(v)
for p in sorted(anchors|set(rows)):
    forms |= {k*p for k in forms if k*p<=limit+1}
forms={k-1 for k in forms if 18128<k-1<=limit}
composites=dict(data['proper_divisors'])
assert len(composites)==len(data['proper_divisors'])
assert forms==set(rows)|set(composites) and not set(rows)&set(composites)
assert all(1<d<q and q%d==0 for q,d in composites.items())

undecided=[]
for q,(m,ps,w) in rows.items():
    assert pow(4,m,q)==1 and m>=1
    rest=m
    for t in ps:
        assert prime(t) and rest%t==0 and pow(4,m//t,q)!=1
        while rest%t==0:rest//=t
    assert rest==1
    # w is a period; an exact order is unnecessary for the repeated-41 test.
    assert pow(41,w,q)==1 and w>0 and w%2**21!=0
    if m%4!=2:continue
    d=m//2
    if any(d%k==0 for k in excluded):continue
    if any(t!=2 and (t<443 or t%8 not in (1,3)) for t in ps):continue
    undecided.append(q)
assert undecided==[4434496357]
# The binary-period survivor's descendants force excess Euler abundance.
q=undecided[0]
forced={q,52813,41983,26407}
assert (q+1)==2*52813*41983 and 52813+1==2*26407
assert all(prime(x) for x in forced)
support=ordinary|forced
num=prod(x+1 for x in support);den=prod(support)
assert num>2*den
print(json.dumps({'session':'sess-20261208-1548-a6cb','cutoff':limit,
    'closed_forms':len(forms),'surviving_ordinary_candidates':len(rows),
    'verified_composite_exclusions':len(composites),'binary_period_survivors':undecided,
    'sole_survivor_impossible_euler_numerator':num,'sole_survivor_impossible_euler_denominator':den,
    'binary_and_repeated_sources_outside_the_fixed_support_at_or_below_cutoff':0,
    'source_certificate_sha256':sha256((P/'source-certificate.json').read_bytes()).hexdigest(),
    'status':'passed'},indent=2))
