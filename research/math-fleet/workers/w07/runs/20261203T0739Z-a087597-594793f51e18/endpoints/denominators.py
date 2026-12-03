"""Exhaustive real and 10-adic denominator filters for a fixed odd denominator c coprime to 10."""
from endpoints import real_tail,adic_endpoint,adic_tail,root
from fractions import Fraction as F
from math import gcd,isqrt
import argparse,json,time


def square_den(f):
    return isqrt(f.denominator)**2==f.denominator


def scan(c):
    t=time.monotonic()
    q=2*c*c
    head_residues={a*a%(10*q) for a in range(10*q) if gcd(a,c)==1}
    tops=set()
    for r in head_residues:
        head,rem=divmod(r,q)
        if square_den(8*real_tail(head,rem,q)):
            tops.add(r)
    adic_residues={b*(b+c)//2%(c*c) for b in range(c*c) if gcd(b,c)==1}
    bottoms=set()
    for n in adic_residues:
        # Replace n/c² with its representative in [-1,0]. Changing it by 1 affects finitely many digits.
        if square_den(1+8*adic_tail(n-c*c,c*c)):
            bottoms.add(n)
    data={'c':c,'head_classes':len(head_residues),'head_remaining':len(tops),
          'tail_classes':len(adic_residues),'tail_remaining':len(bottoms),
          'seconds':round(time.monotonic()-t,3)}
    print(data,flush=True)
    return data


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('moduli',nargs='+',type=int)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    rows=[]
    for c in args.moduli:
        rows.append(scan(c))
        with open(args.out,'w') as f:json.dump(rows,f,indent=2)
        real_tail.cache_clear()
        adic_tail.cache_clear()
