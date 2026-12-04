"""Upper envelope for a positive-strip-transform linear prime-sum certificate."""
from pathlib import Path
import sys,json
from math import isqrt
from itertools import permutations
from collections import Counter
S=Path(__file__).resolve().parent.parent/'ratio2-strict-global';sys.path.insert(0,str(S))
from frobenius import ACT,orbits,fixed,pivots,remainder,records,cycle_type
from intervals import I,PI,SCALE

def main():
    choices={}; generic={}
    for g,(a,m,_) in zip(permutations(range(6)),ACT,strict=True):
        s,t=orbits(a),orbits(m);assert choices.setdefault(s,t)==t
        typ=cycle_type(g)
        if typ not in generic:
            _,tar,_=fixed(s,t)
            forced=Counter(f for mask,f in tar if mask==0)
            generic[typ]=(Counter(f for mask,f in tar),forced)
            assert all(d>=3 for d in forced)
    labels=dict(map(json.loads,(S/'labels.jsonl').read_text().splitlines()));src={};dest={};offset=0
    for p,ms in labels.items():
        src[p],dest[p],d=fixed(ms,choices[tuple(sorted(ms))],offset);offset+=d
    equations=[0]*1426
    for p,j,f,factors in map(json.loads,(S/'valuations.jsonl').read_text().splitlines()):
        assert labels[p][j-1].bit_count()==f
        for i,h in factors:
            if h%2:equations[i]^=src[p][j-1]
    base=pivots(equations);assert len(base)==1426
    actual={p:Counter(f for x,f in rs if not remainder(x,base)) for p,rs in dest.items()}
    total=0;bound=200000;rows=records('prime_data.jsonl'); seen=set()
    for row in rows:
        p=row[0];seen.add(p);logp=I(p).monotone('ln')
        if len(row)==3:
            count=Counter(row[1]);forced=count
        else:
            count,structural=generic[tuple(row[1])];forced=actual.get(p,structural)
        for f,n in count.items():
            q=p**f;power=q;step=4*f*logp
            # Exact denominators for the first powers; then a positive geometric tail.
            for m in range(1,9):
                total+=(step*(n if m%2==0 else forced[f])/(power+1)).hi
                power*=q
            total+=(2*step*n/power).hi
    assert len(seen)==17984 and max(seen)<bound
    # Unmeasured bases p>bound have no forced linear degree-one term.
    extra=(8*45*(I(bound).monotone('ln')+1)/bound).hi
    for p in labels.keys()-seen:
        assert p>bound
        # Add even the full degree-one contribution at every measured rational prime in the tail.
        extra+=(8*45*I(p).monotone('ln')/p).hi
    prime=I(total+extra,total+extra)
    # gamma<H_1000-log(1000)<.578. pi is bounded in the parent certificate.
    assert sum(-(-SCALE//j) for j in range(1,1001))-I(1000).monotone('ln').lo<I('0.578').hi
    metric=prime/45+I('0.578')+(4*PI).monotone('ln')+I('0.2');root=I(2**64*5**50*509**18).monotone('ln')/45
    assert metric.hi<root.lo
    print(json.dumps({'local_basis_dimension':offset,'principal_relations':len(base),'measured_rational_primes':len(actual),'forced_marked_orbits_at_measured_primes':sum(sum(c.values()) for c in actual.values()),'unmeasured_cycle_types_without_forced_degree_one':len(generic),'extra_measured_bases_above_200000':sorted(labels.keys()-seen),'upper_prime_sum_including_infinite_tail':prime.bounds()[1],'upper_normalized_explicit_formula_test':metric.bounds()[1],'lower_log_root_discriminant':root.bounds()[0]},indent=2))
if __name__=='__main__':main()
