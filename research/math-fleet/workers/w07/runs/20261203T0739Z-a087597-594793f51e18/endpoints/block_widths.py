"""Certify divisors c with c² | 10^w-1 for a stated range of H2 block widths."""
import argparse,json
from math import gcd,prod
from pathlib import Path
import sympy


def factor(n):
    f={int(p):int(k) for p,k in sympy.factorint(n).items()}
    assert prod(p**e for p,e in f.items())==n
    return f


def certify(p,certs):
    if p==2 or p in certs:return
    f=factor(p-1)
    for q in f:certify(q,certs)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f):
            certs[p]={'generator':a,'p_minus_one':f}
            return
    raise ValueError('failed prime certification')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-width',type=int,default=34)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    certs={}
    widths={}
    for w in range(1,args.max_width+1):
        f=factor(10**w-1)
        for p in f:certify(p,certs)
        c=prod(p**(k//2) for p,k in f.items())
        widths[w]={'max_c':c,'factorization':f}
        args.out.write_text(json.dumps({'widths':widths,'primes':certs},indent=1)+'\n')
        print(w,c,flush=True)
