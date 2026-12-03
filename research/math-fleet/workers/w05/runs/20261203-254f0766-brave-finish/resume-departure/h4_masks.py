"""Exact integer stage data for rank-four covers in normalized coordinates."""
from bisect import bisect_left
from functools import cache
from itertools import combinations, combinations_with_replacement

# Conservative upper bounds in thousandths of B on three-ray travel.
TAU = {7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117,18:116}
def travel_milli(j):
    return TAU.get(j, 116)  # monotonicity from s=18; no secondary tail needed.

@cache
def payments(s,k):
    powers=[1<<i for i in range(s+1)]
    return sorted({sum(e) for j in range(k+1) for e in combinations_with_replacement(powers,j)})

@cache
def banned(s,cap):
    B=1<<s
    result=set()
    for k in range(1,4):
        opposing=payments(s,k)
        for e in combinations([1<<i for i in range(s)],k):
            u=sum(e)
            if k==3:
                j=s-(e[0].bit_length()-1)
                if j<7 or 1000*u + travel_milli(j)*B>=700*B:
                    continue
            start=bisect_left(opposing,u-cap+1)
            end=bisect_left(opposing,u+cap)
            result.update(abs(v-u) for v in opposing[start:end])
    result.discard(0)
    return result

def table(s,w):
    p=payments(s,3)
    d=sorted(banned(s,3*(1<<s)+w+1))
    return ' '.join(map(str,[len(p),*p,len(d),*d]))+'\n'
