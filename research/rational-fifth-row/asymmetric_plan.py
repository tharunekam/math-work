"""Select primitive asymmetric two-by-two cores and remove reciprocal cross-ratio repetitions."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path


def cores(max_root):
    sums = defaultdict(list)
    for a, d in combinations(range(1,max_root+1),2):
        sums[a*a+d*d].append((a,d))
    groups = defaultdict(list)
    for pairs in sums.values():
        for (a,d),(b,c) in combinations(pairs,2):
            if a<b<c<d and gcd(a,b,c,d)==1:
                value=Fraction(a*d,b*c)
                key=min(value,1/value)
                groups[key].append((a,b,c,d))
    return sorted((min(g,key=lambda q:(q[-1],q)) for g in groups.values()),
                  key=lambda q:(q[-1],q)),sum(map(len,groups.values()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lower',type=int,default=0)
    p.add_argument('--upper',type=int,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();v,n=cores(a.upper);v=[q for q in v if q[-1]>a.lower]
    a.output.write_text(''.join(' '.join(map(str,q))+'\n' for q in v))
    print(len(v),'representatives in band;',n,'primitive ordered cores through upper bound')
