"""Independently verify a universal pairwise-coprime certificate for all inputs of both parities."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import json
from hashlib import sha256

def replay(path):
    data=json.loads(path.read_text())
    wheel,ps,k=data['wheel'],data['primes'],data['k']
    assert wheel==2*prod(ps) and len(ps)==len(set(ps)) and all(q>=3 and all(q%i for i in range(2,q)) for q in ps)
    assert len(data['class_to_family'])==wheel
    fib=[0,1]
    for _ in range(max(max(st) for st in data['shifts'].values())):
        fib.append(fib[-1]+fib[-2])
    for x,(s,t) in data['shifts'].items():
        assert min(s,t)>=2 and fib[s]+fib[t]**2==int(x) and (fib[s]%2 or fib[t]%2)
    max_shift=0
    for n,i in enumerate(data['class_to_family']):
        family=data['families'][i]
        assert len(family)==len(set(family))==k
        for x in family:
            assert str(x) in data['shifts'] and (n-x)%2==1
            max_shift=max(x,max_shift)
        for x,y in combinations(family,2):
            d=abs(x-y)
            assert d>0 and gcd(abs(n-x),d)==1
            residual=d
            while (common:=gcd(residual,wheel))>1:
                residual//=common
            assert residual==1
    return dict(certificate_sha256=sha256(path.read_bytes()).hexdigest(),wheel=wheel,families=len(data['families']),
                distinct_shifts=len(data['shifts']),pairwise_coprime_odd_residuals=k,largest_shift=max_shift,
                inclusive_input_threshold=max_shift+3,checked_classes=wheel,checked_pairs=wheel*k*(k-1)//2)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificates',type=Path,nargs='+')
    args=p.parse_args()
    print(json.dumps([replay(path) for path in args.certificates],indent=2))
