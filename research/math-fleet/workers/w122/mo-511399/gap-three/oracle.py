"""Independent census and direct finite-box checks. Run 'python oracle.py --help'."""
import argparse
import csv
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np
from sympy import factorint


def all_divisors(factors):
    values = [1]
    for p, exponent in factors.items():
        old = values
        values = [v * int(p)**e for e in range(exponent+1) for v in old]
    return values


def square_cases(h_limit, direct=False):
    """For small direct tests, scan every root up to the proven k bound without factoring."""
    rows, counts = {}, Counter()
    for d in (1, 2, 3):
        for h in range(1, h_limit+1):
            polynomial = abs(d*h*h-4)
            factors = factorint(polynomial) if polynomial and not direct else {}
            for gap in range(d, 4, d):
                q = gap//d
                branches = []
                for middle in (1, 2):
                    offsets = [0,middle,3]
                    for index, third in enumerate(offsets):
                        lo, hi = sorted(o for o in offsets if o != third)
                        if hi-lo == gap:
                            branches.append((middle,index,lo,hi,third))
                if not branches:
                    continue
                if polynomial:
                    if direct:
                        sums = range(h+2, q*polynomial+1, 2)
                    else:
                        augmented = dict(factors)
                        if q > 1:
                            augmented[q] = augmented.get(q,0)+1  # q is prime here
                        sums = all_divisors(augmented)
                for middle,index,lo,hi,third in branches:
                    if not polynomial:
                        e = third-lo
                        # Each nonzero integer factor in the difference of squares
                        # is bounded by the absolute constant. Bound |gap*u+2e|.
                        u_bound = (abs(4*e*(gap-e))+abs(2*e))//gap
                        sums = range(h+2, h+2*u_bound+1, 2)
                    for k in sums:
                        if k <= h or (k-h)%2:
                            continue
                        high_root = (k+h)//2
                        low_root = high_root-h
                        input_x, rem = divmod(d*(high_root**2-low_root**2),gap)
                        if rem:
                            continue
                        high_coefficient, rem = divmod(d*high_root**2-1,input_x)
                        if rem or high_coefficient <= hi:
                            continue
                        a = high_coefficient-hi
                        counts[middle,index] += 1
                        product = math.prod((a+o)*input_x+1 for o in (0,middle,3))
                        if math.isqrt(product)**2 == product:
                            key = middle,a,input_x
                            rows[key] = rows.get(key,0) | 1<<index
    return rows,counts


def primitive_cases(m_limit):
    """Use quartic D=10*m²*n²-m⁴-n⁴ and the common endpoint, independently of the C++ min formula."""
    rows, counts = {}, Counter()
    for m in range(2,m_limit+1):
        n = np.arange(1+m%2,m,2,dtype=np.int64)
        n = n[np.gcd(n,m)==1]
        n2 = n*n
        d = 10*m*m*n2-m**4-n2*n2
        assert not np.any(d==0)
        counts[1] += int(np.count_nonzero(d>0))
        counts[2] += int(np.count_nonzero(d<0))
        x = np.abs(d)
        endpoint = 3*(m*m-n2)**2-1
        which = np.flatnonzero(endpoint%x == 0)
        for i in which:
            middle = 1 if d[i]>0 else 2
            input_x = int(x[i])
            a = int(endpoint[i])//input_x - (0 if middle==1 else 3)
            if a>0:
                product = math.prod((a+o)*input_x+1 for o in (0,middle,3))
                assert math.isqrt(product)**2 == product
                rows[middle,a,input_x]=8
    return rows,counts


def primitive_by_hypotenuse(limit):
    """Small-limit check without generating triples from Euclid parameters."""
    rows, counts = {}, Counter()
    for v in range(5,2*limit**2,2):
        for u in range(1,v,2):
            w2 = v*v-u*u
            w = math.isqrt(w2)
            if w*w!=w2 or math.gcd(u,w)!=1:
                continue
            if math.isqrt((v+u)//2)>limit:
                continue
            factors = sorted((3*u*u,2*v*v,6*w*w))
            x = (factors[-1]-factors[0])//3
            middle = (factors[1]-factors[0])//x
            counts[middle]+=1
            a,r = divmod(factors[0]-1,x)
            if a>0 and r==0:
                rows[middle,a,x]=8
    return rows,counts


def brute_rectangle(a_limit,x_limit):
    rows = set()
    for a in range(1,a_limit+1):
        for x in range(1,x_limit+1):
            ends = (a*x+1)*((a+3)*x+1)
            for middle in (1,2):
                product = ends*((a+middle)*x+1)
                if math.isqrt(product)**2==product:
                    rows.add((middle,a,x))
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('H',type=int)
    p.add_argument('M',type=int)
    p.add_argument('tsv',type=Path)
    p.add_argument('--counts',type=Path)
    p.add_argument('--small',action='store_true')
    args=p.parse_args()
    assert 1 <= args.H <= 100000 and 1 <= args.M <= 20000
    if args.small:
        assert args.H<=30 and args.M<=25
    squares,sc=square_cases(args.H)
    primitive,pc=primitive_cases(args.M)
    if args.small:
        assert (squares,sc)==square_cases(args.H,direct=True)
        assert (primitive,pc)==primitive_by_hypotenuse(args.M)
    assert not (squares.keys() & primitive.keys())
    rows=squares | primitive
    with args.tsv.open() as f:
        expected={(int(r['middle']),int(r['a']),int(r['x'])):int(r['mask'])
                  for r in csv.DictReader(f,delimiter='\t')}
    assert rows==expected
    if args.counts:
        parts=args.counts.read_text().split('middle\tprimitive_pairs\twitnesses\n')
        sr=list(csv.DictReader(parts[0].splitlines(),delimiter='\t'))
        assert len(sr)==6 and len(parts)==2
        assert all(sc[int(r['middle']),int(r['square_index'])]==int(r['positive_integral_bases']) for r in sr)
        pr=[list(map(int,line.split('\t'))) for line in parts[1].splitlines()]
        assert len(pr)==2 and all(pc[middle]==cnt for middle,cnt,_ in pr)
    # This box is covered in both branches, with no reference to row discovery order.
    x_box=min(1000,args.H**2//3)
    a_box=min(400,(2*args.M**4-1)//max(1,x_box)-2)
    if x_box>0 and a_box>0:
        assert brute_rectangle(a_box,x_box)=={r for r in rows if r[1]<=a_box and r[2]<=x_box}
    print(json.dumps(dict(H=args.H,M=args.M,matched_witness_rows=len(rows),
                          positive_integral_bases=[[sc[i,j] for j in range(3)] for i in (1,2)],
                          primitive_pairs=[pc[1],pc[2]],brute_a=a_box,brute_x=x_box,
                          direct_parameter_cross_checks=args.small),sort_keys=True))


if __name__ == '__main__':
    main()
