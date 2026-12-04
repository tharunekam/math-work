"""Screen backward shifts after six true divisor budgets on multiples of 360360."""
from bisect import bisect_right
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from collections import defaultdict
import argparse, json

W = 360360
BASE_PRIMES = (2,3,5,7,11,13)
SHIFTS = (1,2,3,4,6,12)
# The sieve uses only this fixed initial segment. No untested prime is excluded.
SCREEN_PRIMES = (17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
FREE_TAIL = (101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179)
def pareto(rows):
    minima={}
    for value,count in rows:
        if count not in minima or value<minima[count]: minima[count]=value
    sizes=[];counts=[]
    for x,t in sorted((v,t) for t,v in minima.items()):
        if not counts or t>counts[-1]:
            sizes.append(x);counts.append(t)
    return sizes,counts

def smooth_records(limit):
    rows=defaultdict(dict)
    def rec(i,x,t):
        if i==len(BASE_PRIMES):
            d=gcd(x,W)
            if x<rows[d].get(t,limit+1):rows[d][t]=x
            return
        p=BASE_PRIMES[i];y=x;e=0
        while y<=limit:
            rec(i+1,y,t*(e+1));e+=1;y*=p
    rec(0,1,1)
    return {g:tuple(zip(*pareto((v,t) for t,v in m.items()))) for g,m in rows.items()}

def forbidden(k):
    return tuple(p for p in SCREEN_PRIMES if any((k-i)%p==0 for i in SHIFTS))

def compute(limit, original):
    smooth=smooth_records(limit)
    cache={}
    @lru_cache(None)
    def rough(banned):
        primes=[p for p in SCREEN_PRIMES if p not in banned]+list(FREE_TAIL)
        assert prod(primes)>limit
        rows=[]
        def rec(i,n,t,cap):
            rows.append((n,t))
            p=primes[i];m=n
            for e in range(1,cap+1):
                m*=p
                if m>limit:break
                rec(i+1,m,t*(e+1),e)
        rec(0,1,1,limit.bit_length())
        return pareto(rows)
    def max_tau(g,banned):
        key=(g,banned)
        if key not in cache:
            x,t=rough(banned)
            cache[key]=max(a*t[bisect_right(x,limit//m)-1] for m,a in smooth[g])
        return cache[key]
    original_rows={int(g):v['maximum_tau'] for g,v in original['rows'].items()}
    kept=[];initial=0; upper=max(original_rows.values())
    for k in range(1,upper-2):
        g=gcd(k,W)
        if original_rows[g]<=k+2:continue
        initial+=1
        if k in SHIFTS:continue
        if max_tau(g,forbidden(k))>k+2:kept.append(k)
    assert initial==original['shifts_requiring_test']
    from hashlib import sha256
    digest=sha256(''.join(f'{k}\n' for k in kept).encode()).hexdigest()
    return {'endpoint_upper_inclusive':limit,'wheel':W,'six_assumed_shifts':SHIFTS,'primes_used':SCREEN_PRIMES,'original_tests':initial,'additional_shifts_sufficient':len(kept),'total_sufficient_including_six':len(kept)+len(SHIFTS),'largest_additional_shift':max(kept,default=0),'offset_list_sha256':digest,'distinct_rough_screens':rough.cache_info().currsize,'distinct_class_screen_pairs':len(cache),'range_check':'sufficient only; largest remaining shift has no asserted attaining survivor'}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('wheel_json',type=Path)
    parser.add_argument('--limit',type=int)
    args=parser.parse_args()
    rows=json.loads(args.wheel_json.read_text())['bounds']
    print(json.dumps([compute(row['endpoint_upper_inclusive'],row) for row in rows if args.limit in (None,row['endpoint_upper_inclusive'])],indent=2))
