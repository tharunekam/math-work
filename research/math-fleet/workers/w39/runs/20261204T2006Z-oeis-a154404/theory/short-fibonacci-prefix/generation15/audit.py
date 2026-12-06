from math import comb, isqrt
from collections import Counter
import json

def digits_ok(n,q):
    while n:
        n,d=divmod(n,q)
        if 2*d>q-1:return False
    return True

def val(n,q):
    r=0
    while n and n%q==0:n//=q;r+=1
    return r

def vp_factorial(n,q):
    z=0
    while n:n//=q;z+=n
    return z

def central_count(a,h,k):
    return sum(x.bit_count()==k for x in range(a,a+h))

checks=Counter(); maxima=[]
for t in range(1,2049):
    c=comb(2*t,t)//(t+1)
    assert val(c,2)==(t+1).bit_count()-1
    for q in (3,5,7,11,13,17,19,23,31,43):
        v=vp_factorial(2*t,q)-2*vp_factorial(t,q)-val(t+1,q)
        assert v>=0 and (c%q==0)==(v>0)
        assert v>0 or digits_ok(t,q) or digits_ok(t+1,q)
        checks['exact_valuation_and_no_carry']+=1
for Y in (511,1023,2047,4095,8191,16383,32767,65535,131071):
    for q in (3,5,7,11,13,17,19,23,31,43):
        k=0;power=1
        while power*q<=Y+2:power*=q;k+=1
        if k<4:continue
        ell=k//2;H=q**ell
        assert H**4>=Y+2
        # Blocks of length H with admissible high base-q digits.
        cells=[a for a in range(0,Y+2,H) if digits_ok((a//H)%(q**(k-ell)),q)]
        assert len(cells)<=((Y+2)//power+1)*((q+1)//2)**(k-ell)
        m=H.bit_length()-1
        # 3 aligned dyadic intervals cover any integer interval of H entries.
        bound=3*comb(m,m//2)
        rows=Counter((t+1).bit_count() for t in range(1,Y+1))
        exc=Counter(); cover=Counter()
        for t in range(1,Y+1):
            if digits_ok(t,q) or digits_ok(t+1,q):exc[(t+1).bit_count()]+=1
        # Union bound on two shifted block covers: j=t+1 when t or t+1 is admissible.
        for a in cells:
            for z in (a,a+1):
                h=min(H,Y+2-z)
                if h<=0:continue
                d=Counter(j.bit_count() for j in range(z,z+h))
                assert max(d.values())<=bound
                checks['binary_interval_bound']+=1
                cover.update(d)
        for w,n in exc.items():
            assert n<=cover[w]<=2*len(cells)*bound
            checks['joint_digit_upper_bound']+=1
        mid=Y.bit_length()//2
        maxima.append([Y,q,k,H,rows[mid],exc[mid],2*len(cells)*bound])
        checks['high_digit_block_inventory']+=1
print(json.dumps({'checks':dict(checks),'central_samples':maxima,'scope':'finite exact regression only'},indent=2,sort_keys=True))
