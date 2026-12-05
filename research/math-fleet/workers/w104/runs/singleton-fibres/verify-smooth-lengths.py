"""Enumerate positive Pell solutions of smooth consecutive-neighbour pairs."""
import argparse
import itertools
import json
import math


def fundamental(D):
    root=math.isqrt(D)
    a=root
    m,den=0,1
    numerator,prior_numerator=1,0
    denominator,prior_denominator=0,1
    while True:
        numerator,prior_numerator=a*numerator+prior_numerator,numerator
        denominator,prior_denominator=a*denominator+prior_denominator,denominator
        if numerator*numerator-D*denominator*denominator==1:
            return numerator,denominator
        m=den*a-m
        den=(D-m*m)//den
        a=(root+m)//den


def smooth(n,primes):
    for p in primes:
        while n%p==0:
            n//=p
    return n==1


def enumerate_lengths(primes):
    results={}
    for count in range(1,len(primes)+1):
        for factors in itertools.combinations(primes,count):
            D=math.prod(factors)
            u,v=fundamental(D)
            if not smooth(v,primes):
                continue
            x,y=1,0
            for j in range(1,max(30,max(primes)+1)+1):
                x,y=u*x+D*v*y,v*x+u*y
                if smooth(y,primes):
                    assert (x-1)*(x+1)==D*y*y and smooth(x-1,primes) and smooth(x+1,primes)
                    assert x not in results
                    results[x]=(D,j)
    return results


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('primes',type=int,nargs='*',default=[2,3,5,7,11,13])
    args=parser.parse_args()
    lengths=enumerate_lengths(args.primes)
    print(json.dumps(dict(primes=args.primes,index_bound=max(30,max(args.primes)+1),
                          eligible_nonGold=sorted(k for k in lengths if k>2 and k%3),
                          pell_certificates={k:lengths[k] for k in sorted(lengths)}),indent=2))
