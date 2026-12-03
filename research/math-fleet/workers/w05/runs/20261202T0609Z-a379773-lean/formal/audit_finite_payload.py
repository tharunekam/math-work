"""Verify the exact checked finite data, using Python's integers and no third-party packages."""
import argparse
from bisect import bisect_left
from functools import cache
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json
import re

BOUND=293388480000
PRIMES=[p for p in range(2,500) if all(p%d for d in range(2,isqrt(p)+1))]


def direct_score(exponents):
    # Each oriented first-factor exponent ranges from 0 to e-1. At least one
    # must be zero and at least one must exceed e/2.
    dp=[1,0,0,0]
    for e in exponents:
        nxt=[0]*4
        for i in range(e):
            flags=int(i==0)+2*int(2*i>e)
            for prior,count in enumerate(dp):
                nxt[prior|flags]+=count
        dp=nxt
    return dp[3]


def parse_rows(source):
    rows=[]
    pattern=r'def row(\d+)\s*:\s*Row\s*:=\s*⟨(\d+),\s*(\d+),\s*\[([\d,\s]+)\]⟩'
    for number,amount,score,exps in re.findall(pattern,source):
        vector=list(map(int,exps.split(',')))
        n=int(amount);s=int(score)
        assert len(vector)>=2 and min(vector)>=1 and max(vector)>=3
        assert n==prod(p**a for p,a in zip(PRIMES,vector)) and s==direct_score(vector)
        rows.append((int(number),n,s))
    rows.sort()
    assert [x[0] for x in rows]==list(range(596))
    assert all(x[1]<y[1] and x[2]<y[2] for x,y in zip(rows,rows[1:]))
    return [x[1] for x in rows],[x[2] for x in rows]


def check(source):
    bank_n,bank_s=parse_rows(source)
    pattern=r'theorem run_(\d+)_(\d+)\s*:\s*fast FiniteBank\.oracle (\d+) (\d+) frames(\d+) (\d+) (\d+) 1 1 1 = true'
    calls={(int(r),int(h)):(int(h2),int(rm),int(rf),int(lower),int(initial))
           for r,h,h2,rm,rf,lower,initial in re.findall(pattern,source)}
    intended=set()
    nodes={}
    for r in range(1,17):
        caps=[]
        for p in PRIMES[:r]:
            t=1;l=0
            while t<=PRIMES[r]*PRIMES[r+1]:t*=p;l+=1
            caps.append(2*l+1)
        @cache
        def meta(i):
            u=caps[:i+1]
            return (prod(p**e for p,e in zip(PRIMES,u)),prod(PRIMES[:i+1]),prod(u),
                    prod(a-1 for a in u),prod(a//2+1 for a in u))
        for h in range(2,caps[-1]+1):
            intended.add((r,h));key=f'{r},{h}'
            initial=PRIMES[r]*PRIMES[r-1]**h
            assert calls[r,h]==(h,r-1,r,h,initial)
            nodes[key]=0
            def visit(i,least,v,A,B,C):
                nodes[key]+=1
                upper_value,prime_product,ua,ub,uc=meta(i)
                if upper_value*v<=BOUND:return
                if r>1 and h*B*ub*4**(r-1)+3**(r-1)*A*ua<=A*ua*4**(r-1):return
                ix=bisect_left(bank_s,ua*A*h-uc*C*(h//2+1))
                if ix<len(bank_s) and bank_n[ix]<prime_product**least*v:return
                assert i>=0,(r,h,least,v)
                for e in range(least,caps[i]+1):
                    visit(i-1,e,PRIMES[i]**e*v,e*A,(e-1)*B,(e//2+1)*C)
            visit(r-2,h,initial,1,1,1)
    assert set(calls)==intended
    assert sum(nodes.values())==52894
    return {'goal':'Finite portion of the corrected record theorem for m > 293388480000.',
            'verified_bank_rows':len(bank_n),'verified_rank_and_last_exponent_cases':len(intended),
            'total_nodes_in_independent_python_replay':sum(nodes.values()),
            'largest_single_case_nodes':max(nodes.values()),
            'payload_scope':'Parsed literal Lean row amounts and benefits and verified them against prime products and independent four-state divisor counting. Parsed each actual Lean closed call and checked rank, last exponent, lower floor and initial amount. Replayed every branch with exact integer arithmetic. This is independent of the recorded Lean kernel verification.'}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--standalone',type=Path)
    args=parser.parse_args()
    if args.standalone:
        text=args.standalone.read_text()
        report=check(text)
        report['standalone_sha256']=sha256(args.standalone.read_bytes()).hexdigest()
    else:
        home=Path(__file__).parent
        files=[*sorted(home.glob('BankRows*.lean')),*sorted(home.glob('CheckRank*.lean'))]
        report=check('\n'.join(p.read_text() for p in files))
        report['modular_inputs']={p.name:sha256(p.read_bytes()).hexdigest() for p in files}
    print(json.dumps(report,indent=2))
