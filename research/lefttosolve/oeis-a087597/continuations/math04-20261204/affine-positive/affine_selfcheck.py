"""Direct rational-prefix and direct integer-instance checks of the affine formula."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import hashlib
import json
from affine_identity import full_candidate,order10,real_endpoint,rational_root


def prefix_check(a,d,places):
    u=F(a*a,2*d*d)
    gamma=real_endpoint(a,d)
    scale=1
    while u<1:
        scale*=100
        u*=100
    head,r=divmod(u.numerator,u.denominator)
    dec=[int(digit) for digit in str(head)]
    for _ in range(places):
        num,r=divmod(10*r,u.denominator)
        dec.append(num)
    val=0
    for a,b in zip(dec,dec[1:]):val=10*val+abs(a-b)
    assert val<=gamma*scale*10**places<=val+1


def digit_difference(x):
    last=x%10
    x//=10
    value=0
    place=1
    while x:
        current=x%10
        value+=place*abs(current-last)
        x//=10
        last=current
        place*=10
    return value


def main():
    counts={'rational_prefix_checks':0,'affine_profiles':0,'extra_direct_specializations':0}
    rows=[]
    for d in (3,7,9,11,13,21,37,41,101):
        for a in (1,2,d+1):
            if gcd(a,d)!=1:continue
            prefix_check(a,d,180)
            counts['rational_prefix_checks']+=1
            for b in (-a, -a+d, -a-137*d, -a+103*d):
                result=full_candidate(a,b,d)
                assert result['valid'] and not result['square_identity']
                Q=result['base']
                A0,A1,A2=map(F,result['derivative_coefficients'])
                first=result['first_exponent_in_base_Q']
                # The four direct evaluations in the constructor covered exponents first..first+3.
                t=4
                index=(a*Q**(first+t)+b)//d
                assert digit_difference(index*(index+1)//2)==A0+A1*Q**t+A2*Q**(2*t)
                counts['extra_direct_specializations']+=1
                counts['affine_profiles']+=1
        rows.append(dict(d=d,period=order10(d*d)))
    assert rational_root(F(25,169))==F(5,13) and rational_root(F(5,169)) is None
    files=[Path(__file__),Path(__file__).with_name('affine_identity.py')]
    print(json.dumps(dict(counts=counts,controls=rows,parameters='a=1,2,d+1 and b=-a+id, i in {0,1,-137,103}',
                          known_negative_regressions_only=True,
                          source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}),indent=2))


if __name__=='__main__':main()
