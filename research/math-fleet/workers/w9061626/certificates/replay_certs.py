"""Verify the published range via modular powers, independent of the producer's rank calculation.

Modulo Q = q^(floor(log_q(35))+1), require p^e * c = x_p-x_q.
If g = gcd(x_p-x_q,Q), this is equivalent to one congruence on e
modulo ord_(Q/g)(p), or it is impossible. Compare every admissible c.
Use the canonical parent only to identify which rank tests it applies; check
every packed row first against the actual powers. The digit order is checked
by consuming the declared exact length of each individual first-offset tree.
"""
from functools import cache
from itertools import product
from math import gcd,prod
from pathlib import Path
from collections import Counter
import argparse
import gzip
import hashlib
import json
import time

WIDTH = 36
OWNERS = (2,3,23,11,13,5,7,17,19,29,31)
sequences = {}
stats = Counter()
def pow_list(p, bound):
    out=[1]
    while out[-1]*p<=bound:out.append(out[-1]*p)
    return out

def validate_tables(lines):
    for line in lines:
        p,m,t,*ranks=map(int,line.split())
        orbit={pow(p,e,m):e for e in range(t)}
        assert len(orbit)==t and pow(p,t,m)==1
        assert len(ranks)==m and all((r==orbit[i] if i in orbit else t<=r)for i,r in enumerate(ranks))
        sequences[p,m]=tuple(pow(p,-e,m)for e in range(t))
        stats['validated_rank_cells']+=m
        stats['validated_rank_tables']+=1

@cache
def constraint(p,q,d):
    modulus=pow_list(q,WIDTH-1)[-1]*q
    factor=gcd(d,modulus)
    reduced=modulus//factor
    inverse_powers=sequences.get((p,reduced))
    if inverse_powers is None:return factor,None
    # The key is the cofactor residue after cancelling factor from p^e*c=d (mod Q).
    target=d//factor
    residues=[-1]*reduced
    for e,ep in enumerate(inverse_powers):residues[target*ep%reduced]=e
    return factor,(factor,reduced,len(inverse_powers),residues)

@cache
def candidates(remaining,gap):
    return tuple(prod(v) for v in product(*(pow_list(p,gap) for p in remaining)))

def check_pivot(state, remaining, digit):
    p,x=state[-digit]
    delta=[constraint(p,q,x-y) for q,y in state if q!=p]
    known=prod(g for g,_ in delta)
    conditions=[r for _,r in delta if r is not None]
    positions=[y for _,y in state]
    gap=WIDTH-1-min(x-min(positions),max(positions)-x)
    for unknown in candidates(remaining,gap):
        cofactor=known*unknown
        matches=[]
        for g,m,t,choices in conditions:
            rank=choices[(cofactor//g)%m]
            if rank<0:break
            if any((rank-other)%gcd(t,period) for other,period in matches):break
            matches.append((rank,t))
        else:raise AssertionError(('claimed pivot survives',state,remaining,digit,cofactor))
    stats['confirmed_pivots']+=1

def scan(state,remaining,digits):
    digit=next(digits)
    assert 0<=digit<=len(state)
    if digit:
        check_pivot(state, remaining, digit)
        return
    assert remaining
    stats['confirmed_expansions']+=1
    p,*rest=remaining
    occupied={x for _,x in state}
    for x in range(-35,36):
        if all(0<abs(x-y)<36 for y in occupied):
            scan(state+((p,x),),tuple(rest),digits)

def replay(path,start,end):
    seeds=Counter()
    splits=Counter()
    with gzip.open(path,'rt')as file:
        for line in file:
            i,j,n,hex_string=line.split()
            i,j,n=map(int,(i,j,n))
            if not start<=i<=end:continue
            assert i in range(25,35) and j==splits[i] and j<71
            splits[i]+=1;seeds[i]+=n
            initial=((2,0),(3,i-35))
            x=j-35
            valid=all(0<abs(x-y)<36 for _,y in initial)
            if not valid:
                assert n==0 and hex_string=='0'
                stats['excluded_initial_offsets']+=1
                continue
            assert n==len(hex_string)
            digits=iter(map(int,reversed(hex_string)))
            scan(initial+((23,x),),OWNERS[3:],digits)
            assert next(digits,None) is None
            stats['initial_certificate_trees']+=1
    assert splits==Counter({i:71 for i in range(start,end+1)})
    assert sum(seeds.values())==stats['confirmed_pivots']+stats['confirmed_expansions']
    return dict(seeds)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tables',type=Path);parser.add_argument('certificates',type=Path)
    parser.add_argument('--first',type=int,default=25);parser.add_argument('--last',type=int,default=34)
    args=parser.parse_args();epoch=time.monotonic()
    with args.tables.open() as t:validate_tables(t)
    seeds=replay(args.certificates,args.first,args.last)
    payload={'width':36,'initial_prime':23,'remaining_prime_order':OWNERS[3:],
             'file_sha256':hashlib.sha256(args.certificates.read_bytes()).hexdigest(),
             'rank_export_sha256':hashlib.sha256(args.tables.read_bytes()).hexdigest(),
             'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'elapsed_seconds':round(time.monotonic()-epoch,2),'per_seed_nibbles':seeds,**stats}
    print(json.dumps(payload,indent=2))
