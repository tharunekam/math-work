from bisect import bisect_right
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import json
here=Path(__file__).parent
base=here.parent
geo=json.loads((base/'primitive-offset-gap/receipt.json').read_text())
mod=prod((3,7,11,19,23,31))
def powers(base,limit):
    out=[1]
    while out[-1] <= limit//base:
        out.append(out[-1]*base)
    return out
def exact_offset(n):
    ans=0
    for u,v in ((1,1),(1,4),(4,1)):
        second=[v*z for z in powers(25,n//v)]
        for first in powers(9,n//u):
            nchoices=bisect_right(second,n-u*first)
            if nchoices:
                ans=max(ans,u*first+second[nchoices-1])
    return ans
for r in geo:
    n=int(r['n']); b,k=r['b'],r['k']
    m=min(2*3**b,5**k)
    x=isqrt(n-6)
    assert x%2==1 and x*x+6==n and m-2<=x<m and n<m*m
    fe=exact_offset(n)
    assert fe==int(r['largest_offset'])==9**b+4*25**(k-1)
    assert n-fe==int(r['unavoidable_slack']) and (n-fe)*10**9//n==r['slack_parts_per_billion']
N=250000
all_offsets=sorted({u*x+v*y for x in powers(9,N) for y in powers(25,N) for u,v in ((1,1),(4,1),(1,4)) if u*x+v*y<=N})
for n in range(2,N+1):
    f=all_offsets[bisect_right(all_offsets,n)-1]
    assert 100*f>41*(n-1)
optimal=json.loads((base/'primitive-terminals/optimal-receipt.json').read_text())
tally=[]
for line in (here/'class-results.txt').read_text().splitlines():
    if line.startswith('distribution '):
        _,t,n=line.split()
        tally.append((int(t),int(n)))
digest=sha256(json.dumps(tally,separators=(',',':')).encode()).hexdigest()
assert digest==optimal['earliest_failure_distribution_sha256']
def norm(x):
    return any(a*a+isqrt(x-a*a)**2==x for a in range(isqrt(x)+1))
zero=json.loads((base/'primitive-terminals/receipt.json').read_text())
for row in zero['shapes']:
    u,v,scale=row['shape']; b,d=row['endpoint_exponents']; t=scale*row['threshold']
    n=u*9**b+v*25**d+t
    assert str(n)==row['endpoint_input'] and n%mod==0 and n%8==7 and not norm(t)
    assert prod(p**e for p,e in row['endpoint_factors'])==row['threshold']
for key in ['endpoint','positive_example']:
    w=optimal[key]; b,d=w['b'],w['d']; u,v=w['shape']; t=w.get('gap',0) if key=='endpoint' else w['x']**2+w['y']**2
    n=u*9**b+v*25**d+t
    assert n%8==7 and n%mod==1783397 and str(n)==w['n'] and norm(t)==(key=='positive_example')
    assert pow(25,495,8*mod)==1
    assert (u*9**b+v*25**(d+495)+t)%(8*mod)==n%(8*mod)
r=next(r for r in geo if r['b']==14 and r['k']==10)
rr=Fraction(int(r['unavoidable_slack']),int(r['n']))
result={'geometry_examples_replayed':len(geo),'universal_inequality_finite_check':[2,N],
 'finite_example_exact_slack':[rr.numerator,rr.denominator],
 'first_failure_distribution_sha256':digest,'nonempty_distribution_entries':len(tally),'classes_counted':sum(n for _,n in tally),
 'runner_up_first_failing_raw_gap':tally[-2][0],'number_of_runner_up_classes':tally[-2][1],'top_first_failing_raw_gap':tally[-1][0],'number_of_top_classes':tally[-1][1],
 'explicit_endpoint_inputs_replayed':5,'exponent_shift_period_mod_8M':495}
print(json.dumps(result,indent=2))
