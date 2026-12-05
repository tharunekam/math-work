"""Remove a chain's last nominal 53-adic unit when all feasible allocations fail."""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json
from replay_terminal_openssl import FermatBaseTwo
from terminal_reachability import primes_through


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('candidates',type=Path)
    parser.add_argument('bits',type=int)
    parser.add_argument('--begin',type=int,default=0)
    parser.add_argument('--end',type=int,default=1<<30)
    parser.add_argument('--trial',type=int,default=2000)
    args=parser.parse_args()
    M=1<<args.bits
    powers=[1]
    while powers[-1]*53<=M:powers.append(53*powers[-1])
    coeffs=sorted({odd*(1<<u) for odd in (1,13) for u in range(1,8) if odd*(1<<u)<106})
    sieve=prod(primes_through(args.trial))
    F=FermatBaseTwo()
    @lru_cache(32768)
    def possible_prime(n):
        if n<=53 or n%3!=1:return n in (3,5,7,13,19,31,37,43)
        if n<=args.trial:return all(n%p for p in primes_through(int(n**0.5)))
        return gcd(n,sieve)==1 and F.test(n)
    def allocation(t, rem, room):
        # Model only the existence of some ancestors attaining rem. Ending at
        # a non-seed merely enlarges the feasibility test.
        for c in coeffs:
            if c>room:break
            y=c*powers[rem]*t-1
            if y<M and possible_prime(y):return True
        for c in coeffs:
            if 2*c>room:break
            y=c*t
            for w in range(rem):
                if y>=M:break
                if possible_prime(y-1) and allocation(y-1,rem-w,room//c):return True
                y*=53
        return False
    try:
        for i,line in enumerate(args.candidates.read_text().splitlines()):
            if i<args.begin or i>=args.end:continue
            u,v=map(int,line.split());t=(powers[v]<<u)-1
            if t<=3 or t>=M:continue
            room=(M-2)//(t-1)
            d=bisect_right(powers,room//2)-1
            if d<=0:continue
            slack=room//powers[d]
            if not 2<=slack<106:raise ValueError(slack)
            if not allocation(t,d,slack):print(u,v,d,flush=True)
    finally:F.close()


if __name__=='__main__':main()
