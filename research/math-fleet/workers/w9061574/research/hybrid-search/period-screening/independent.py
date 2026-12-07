"""Condition exactly on mutually independent prime fibers to refine a residual union bound.

The selected fibers have period coprime to 84 and to each other's periods. This
makes their source characters independent of the 5/7 cut and the seventh grid.
For another prime p, every pivot with period coprime to e_p is independent of
p's event and of the conditioning data. The event surviving all those pivot
complements therefore has the displayed product bound.
"""
from fractions import Fraction
from math import gcd,prod
from pathlib import Path
import argparse,json
import screen

def events_for(pool,divisors):
    return [(p,e,x,y) for e in divisors for p,x,y in pool.get(e,())]

def conditional_bound(events):
    candidates = sorted((e,p) for p,e,x,y in events if gcd(e,84)==1)
    pivots = []
    for e,p in candidates:
        if all(gcd(e,order)==1 for order,prime in pivots):
            pivots.append((e,p))
    selected={p for e,p in pivots}
    mass=1-prod(Fraction(e-1,e) for e,p in pivots)
    pure=seventh=mass
    for p,e,x,y in events:
        if p in selected:
            continue
        factor=prod(Fraction(order-1,order) for order,prime in pivots if gcd(order,e)==1)
        pure+=factor*x
        seventh+=factor*y
    return dict(pivots=[dict(prime=p,order=e) for e,p in pivots],
                pure=str(pure),seventh=str(seventh),pure_pass=pure>=1,seventh_pass=seventh>=1)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--period-limit',type=int,default=250000000)
    a=parser.parse_args()
    pool=screen.make_pool()
    quick={e:max(sum(float(x) for _,x,y in rs),sum(float(y) for _,x,y in rs)) for e,rs in pool.items()}
    basis=(2,3,5,7,11,13,17,19,23);maxima=(9,5,3,2,1,1,1,1,1)
    screened=0;qualifying=[]
    named={7207200,10810800};diagnostics={}
    def walk(i,t,divisors):
        nonlocal screened
        if i==len(basis):
            if t%12 or sum(quick.get(e,0.) for e in divisors)<1-1e-9:
                return
            screened+=1
            events=events_for(pool,divisors)
            result=conditional_bound(events)
            if t in named:diagnostics[t]=result
            if result['pure_pass'] or result['seventh_pass']:
                qualifying.append(dict(period=t,subset_prime_count=len(events)+2,**result))
            return
        q=basis[i];ds=divisors.copy();power=1
        for j in range(maxima[i]+1):
            if t*power>a.period_limit:break
            if j:ds.extend(d*power for d in divisors)
            walk(i+1,t*power,ds);power*=q
    walk(0,1,[1])
    qualifying.sort(key=lambda x:x['period'])
    print(json.dumps(dict(prime_limit=screen.PRIME_LIMIT,period_limit=a.period_limit,
        basis=basis,maximum_exponents=maxima,periods_preselected=screened,
        named_periods=diagnostics,qualifying_count=len(qualifying),qualifying=qualifying),indent=2))
if __name__=='__main__':main()
