"""Search for low odd parts of multiplicative orders at residual dyadic levels."""
import argparse
import json
from sympy import isprime


Q = 970157363036161


def scan(k,bound,limit):
    candidates=[]
    for j in range(1,bound+1):
        p=1+(j<<(k+1))
        if not isprime(p):continue
        # If the odd part d of ord_p(Q) is at most limit, then d|j and a^d=-1.
        a=pow(Q,1<<k,p)
        for d in [1]+[z for z in range(3,min(j,limit)+1,2) if j%z==0]:
            if pow(a,d,p)==p-1:
                candidates.append([d,p]);break
    return sorted(candidates)


if __name__=='__main__':
    app=argparse.ArgumentParser();app.add_argument('bound',type=int);app.add_argument('limit',type=int);app.add_argument('k',nargs='+',type=int);a=app.parse_args()
    for k in a.k:
        print(json.dumps({'k':k,'bound':a.bound,'odd_limit':a.limit,'hits':scan(k,a.bound,a.limit)}),flush=True)
