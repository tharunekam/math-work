"""Verify exact extremal offsets by enumerating the three primitive shapes."""
import json


def powers(g,n):
    x=1
    while x<=n:
        yield x
        x*=g


def check(b,k):
    a, z = 2*3**b, 5**k
    m = min(a,z)
    x = 2*(m//2)-1
    n = x*x+6
    first = list(powers(9,n))
    second = list(powers(25,n))
    got = max(s for u in first for v in second for s in (u+v,4*u+v,u+4*v) if s<=n)
    predicted = 9**b + 4*25**(k-1)
    assert n % 8 == 7 and n < m*m and n == 1+1+4+x*x
    assert got == predicted and 100*got > 41*(n-1)
    return dict(b=b,k=k,n=str(n),largest_offset=str(got),unavoidable_slack=str(n-got),
                slack_parts_per_billion=(n-got)*10**9//n)


if __name__=='__main__':
    print(json.dumps([check(b,k) for b,k in [(8,6),(11,8),(14,10),(36,25),(140,96),(203,139)]],indent=2))
