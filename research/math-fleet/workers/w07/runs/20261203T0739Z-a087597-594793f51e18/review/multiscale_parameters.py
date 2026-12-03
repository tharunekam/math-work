"""Compute top and bottom endpoint filters for (a*z^4+b*z^2+d*z+e)/3."""
import argparse
from math import isqrt
from pathlib import Path


def diff_digits(s):
    return int("".join(str(abs(ord(x)-ord(y))) for x,y in zip(s,s[1:])) or "0")


def square(n):
    return isqrt(n)**2 == n


def upper_pass(a,b):
    r = 5*a*a % 9
    places = len(str(abs(a*b)))+2
    integer, tail = divmod(r*10**places+a*b, 9)
    ends = [(integer,tail)] if tail else [(integer,0),(integer-1,9)]
    for prefix,h in ends:
        digits = str(r)+str(prefix).zfill(places)+str(h)
        if square(5*diff_digits(digits)):
            return True
    return False


def lower_pass(e):
    n = e*(e+3)//2
    places = len(str(abs(n)))+3
    modulus = 10**places
    x = n*pow(9,-1,modulus) % modulus
    value = diff_digits(str(x).zfill(places))
    return square(1+8*value)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("bound",type=int)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    n=args.bound
    with args.output.open("w") as out:
        for e in range(-n,n+1):
            if lower_pass(e):
                print(0,e,file=out)
        for a in (1,2,4):
            for b in range(-n,n+1):
                if b and upper_pass(a,b):
                    print(a,b,file=out)
