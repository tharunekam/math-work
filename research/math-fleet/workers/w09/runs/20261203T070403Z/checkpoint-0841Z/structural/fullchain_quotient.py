"""Focused exact adjacent-divided-derivative checks for the full ordered chain.

This imports the independently implemented original coefficient evaluator.
All returned coefficients have scale 2^n*n^(2n-2). It is exploratory evidence,
not a proof of any uniform positivity claim.
"""
from functools import lru_cache
from pathlib import Path
import argparse,json,sys,time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'search'))
from exact_coefficients import evaluate


@lru_cache(maxsize=10000)
def coefficient(exponents):
    return evaluate((1,)*len(exponents),exponents)['scaled_difference']


def shifted(exponents,*positions):
    out=list(exponents)
    for pos in positions:out[pos]+=1
    return tuple(out)


def quotient(exponents,k):
    """Q_k=(partial_(x_(k+1)) F-partial_(x_k)F)/(x_(k+1)-x_k).

    x_i=sum_(j<=i)y_j, zero-based indexing, 1<=k<=n-2.
    The fixed minimum x_0 is excluded from the selected pair.
    """
    n=len(exponents)
    assert 1<=k<=n-2 and sum(exponents)==2*n*(n-1)-2
    total=2*(exponents[k+1]+2)*coefficient(shifted(exponents,k+1,k+1))
    total-=(exponents[k]+1)*coefficient(shifted(exponents,k,k+1))
    if k+2<n:
        total-=(exponents[k+2]+1)*coefficient(shifted(exponents,k+1,k+2))
    return total


def contraction(exponents):
    """Return (n-1) times the mean-contraction operator coefficient.

    K=Sum_(j>=1)y_j partial_yj G - mu partial_y1 G,
    mu=Sum_(j>=1)(n-j)y_j/(n-1), G=F(prefix y).
    """
    n=len(exponents)
    assert sum(exponents)==2*n*(n-1)
    total=(n-1)*sum(exponents[2:])*coefficient(tuple(exponents))
    for j in range(2,n):
        if exponents[j]:
            moved=list(exponents);moved[1]+=1;moved[j]-=1
            total-=(exponents[1]+1)*(n-j)*coefficient(tuple(moved))
    return total


def focused(n):
    start=time.monotonic();checks=[]
    # These are the images obtained by putting the two distinguished powers
    # of the exact two-chain counterexample on consecutive full-chain gaps.
    for k in range(1,n-1):
        ex=[4]+[2*n+2]*(n-1);ex[k]=ex[k+1]=n
        value=quotient(tuple(ex),k)
        checks.append({'k':k,'exponents':ex,'coefficient':str(value),'sign':(value>0)-(value<0)})
    return {'n':n,'kind':'two-chain-obstruction profile at each adjacent-pair position',
            'checks':checks,'seconds':round(time.monotonic()-start,3)}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',nargs='+',type=int)
    args=p.parse_args()
    for n in args.n:print(json.dumps(focused(n)),flush=True)
