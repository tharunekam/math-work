"""Exact centered-root prefix lifts; inputs are from the published OEIS A087597 entry."""
import json
from collections import Counter
from math import isqrt

SEEDS = (0,1,3,6,10,21,28,36,45,55,66,78,105,171,465,528,561,666,2211,4465,
         7503,16836,18336,22791,44850,53628,55278,82621,105111,114003,333336,
         427350,828828,2220778,2256750,3136260,3373503,3454506,3927003,
         5443350,6175855,7552441)


def diff(m):
    digits = str(m)
    result = 0
    for a,b in zip(digits,digits[1:]):
        result = 10*result + abs(ord(a)-ord(b))
    return result


def discr(m):
    return 8*m+1


def root(m):
    x=isqrt(discr(m))
    return x if x*x==discr(m) else None


def evaluate(seed, prefix, width, sign):
    x,y=root(seed),root(diff(seed))
    assert x and y
    q=10**width
    xprime=4*prefix*q+sign*x
    if xprime <= x:
        return None
    mprime=(xprime*xprime-1)//8
    assert mprime==2*prefix*prefix*q*q+sign*prefix*x*q+seed
    delta=diff(mprime)
    yprime=root(delta)
    if not yprime:
        return None
    # Modulo 10^(w-1), the LOW internal differences of the original
    # w digits agree, including any zero-padding of the suffix.
    if width <= len(str(seed)):
        digit_mod = 10**(width-1)
        assert (delta-diff(seed))%digit_mod==0
    # Classify the strongest seam-preserving relation at the full block size.
    K, rem = divmod(delta-diff(seed), q)
    branch = 'seam-changed'
    if rem == 0:
        if yprime==y:
            branch='same-output'
        elif (yprime-y)%(4*q)==0 or (yprime+y)%(4*q)==0:
            branch='unmixed'
        elif y%5:
            even_side = (yprime-y)//2
            odd_side = (yprime+y)//2
            if even_side%2:
                even_side,odd_side=odd_side,even_side
            assert even_side%(2**(width+1))==0 and odd_side%(5**width)==0
            u,v=even_side//(2**(width+1)),odd_side//5**width
            assert K==u*v and abs(5**width*v-2**(width+1)*u)==y
            branch='mixed'
        else:
            branch='ramified-at-five'
    return dict(start=seed,finish=mprime,width=width,prefix=prefix,sign=sign,
                old_x=x,old_y=y,new_x=xprime,new_y=yprime,branch=branch)


if __name__=='__main__':
    hits=[]
    start_bounds=Counter()
    for seed in SEEDS:
        x=root(seed)
        assert x and root(diff(seed))
        # Test a root-length window and a distinct input-length window.
        # Restrict to genuine prefixes and at most two more digits than the input.
        ws=sorted({len(str(x))+i for i in range(-1,3)} |
                  {len(str(seed))+i for i in range(-1,3)})
        for w in ws:
            if w<2:
                continue
            for a in range(1,256):
                for sign in [-1,1]:
                    start_bounds[w]+=1
                    row=evaluate(seed,a,w,sign)
                    if row:hits.append(row)
    print(json.dumps({'seed_source':'OEIS A087597 published terms, ending at 7552441',
                      'seeds':len(SEEDS),'attempts_by_width':dict(start_bounds),
                      'hits':hits,'branch_counts':dict(Counter(r['branch'] for r in hits))},indent=2))
