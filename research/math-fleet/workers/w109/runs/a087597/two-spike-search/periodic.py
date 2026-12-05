"""Period-60 exact congruence screen for the tail r>=2, s>2r, L=2s+w.
Each bit 0..59 represents that residue of w; w still has no upper bound.
"""
from itertools import product
from math import isqrt
from pathlib import Path
import argparse, json

def branches():
    out = []
    for u in [0, 1, 5, 6]:
        for signs in product((-1, 1), repeat=5):
            a = u
            for jump, move in zip((1, 2, 1, 4, 2), signs):
                a -= move * jump
                if not 0 <= a <= 9:
                    break
            else:
                if a:
                    out.append((u, a, signs))
    return out

def primes_to(bound):
    return [p for p in range(3, bound+1, 2) if p != 5 and all(p % d for d in range(2, isqrt(p)+1))]

def cache(p, period):
    powers = [pow(10,i,p) for i in range(period)]
    qr = {v*v % p for v in range(p)}
    masks = [[sum(1 << i for i, t in enumerate(powers)
                 if (u+t) % p == 0 or (((u+t) % p in qr) == bool(sq)))
            for u in range(p)] for sq in range(2)]
    args = {a:(pow(8*a,-1,p),int(8*a%p in qr)) for a in range(1,10) if (8*a)%p}
    return (p, powers, qr, masks, args)

def viable(primes,period,r,s,u,a,sgn):
    remaining=(1<<period)-1
    for p, pw, qr, masks, args in primes:
        x,y,zz=pw[r%period],pw[s%period],pw[(-2*s)%period]
        b=(9-8*u+80*(sgn[0]*x+2*sgn[1]*x*x+sgn[2]*y+4*sgn[3]*x*y+2*sgn[4]*y*y))%p
        if a in args:
            inverse,sq=args[a]
            remaining &= masks[sq][b*inverse*zz%p]
        elif b not in qr:
            remaining=0
        if not remaining:break
    return remaining

def exact_word(r,s,w,u,a,sgn):
    x,y=10**r,10**s
    t2=9-8*u+80*(sgn[0]*x+2*sgn[1]*x*x+sgn[2]*y+4*sgn[3]*x*y+2*sgn[4]*y*y)+8*a*10**(2*s+w)
    m,rest=divmod(t2-9,72)
    assert not rest and len(str(m))==2*s+w
    digits=str(m)
    out=int(''.join(str(abs(ord(c)-ord(d))) for c,d in zip(digits,digits[1:])))
    assert out==(2*(x+y))*(2*(x+y)+1)//2
    return m,t2

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--period',type=int,default=60)
    cli.add_argument('--prime-bound',type=int,default=2500)
    cli.add_argument('--out',default='periodic-60.json')
    opts=cli.parse_args()
    period=opts.period
    pp=[p for p in primes_to(opts.prime_bound) if pow(10,period,p)==1]
    primes=[cache(p,period) for p in pp]
    words=branches()
    for branch in words:
        for r,s,w in [(2,5,2),(3,8,3),(4,15,7)]:
            m,t2=exact_word(r,s,w,*branch)
            mask=viable(primes,period,r,s,*branch)
            assert ((mask>>(w%period))&1)==all(t2%p in qr for p,pw,qr,masks,args in primes)
    surviving={}
    for r in range(period):
        for s in range(period):
            union=0
            for br in words:
                union |= viable(primes,period,r,s,*br)
            if union:
                surviving[f'{r},{s}']=hex(union)
    result={'period':period,'regime':'r>=2, s>2r, w=L-2s>=2','primes':pp,'branches':len(words),'pairs_passing':len(surviving),'pairs_total':period**2,
            'triples_passing':sum(int(m,16).bit_count() for m in surviving.values()),'triples_total':period**3,'allowed_w_masks':surviving}
    Path(opts.out).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k!='allowed_w_masks'},flush=True)

if __name__=='__main__':main()
