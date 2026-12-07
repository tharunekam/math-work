"""Exact real endpoint and full rational quadratic identity at any supplied affine index."""
import argparse
import json
import sys
from fractions import Fraction as F
from math import gcd,isqrt

if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def digits_delta(word):
    return ''.join(str(abs(ord(a)-ord(b))) for a,b in zip(word,word[1:]))


def integer_delta(word):
    return int(digits_delta(word) or '0')


def rational_root(value):
    if value<0:return None
    a,b=isqrt(value.numerator),isqrt(value.denominator)
    return F(a,b) if a*a==value.numerator and b*b==value.denominator else None


def real_endpoint(a,d):
    assert a>0 and d>1 and gcd(d,10*a)==1
    scale=1
    while a*a*scale<2*d*d:scale*=100
    I,remainder=divmod(a*a*scale,2*d*d)
    tenth,remainder=divmod(10*remainder,2*d*d)
    assert remainder%2==0
    start=r=remainder//2
    word=[]
    while True:
        digit,r=divmod(10*r,d*d)
        word.append(str(digit))
        if r==start:break
    cycle=''.join(word)
    N=integer_delta(cycle+cycle[0])
    repeated=F(N,10**len(cycle)-1)
    value=(integer_delta(str(I))+F(abs(I%10-tenth),10)+(abs(tenth-int(cycle[0]))+repeated)/100)/scale
    return value


def order10(modulus):
    r=10%modulus
    L=1
    while r!=1:
        r=10*r%modulus
        L+=1
    return L


def full_candidate(a,b,d,L=None):
    """Use n_j=(a*10^(Lj)+b)/d, or a chosen multiple L of ord_(d²)(10)."""
    if a<=0 or d<=1 or gcd(d,10*a)!=1:raise ValueError('expected a positive reduced slope and d>1 prime to ten')
    if (a+b)%d:return dict(valid=False,reason='index nonintegral in this phase')
    L=L or order10(d*d)
    if L<1 or pow(10,L,d*d)!=1:raise ValueError('the chosen L must be divisible by the full repetend period')
    Q=10**L
    A=F(a*a,2*d*d);B=F(a*(2*b+d),2*d*d);C=F(b*(b+d),2*d*d)
    shift=1
    while A*Q**(2*shift)<1:shift+=1
    A*=Q**(2*shift)
    B*=Q**shift
    H=A//1
    alpha=A-H
    beta=(A+B)%1
    assert 0<alpha<1 and 0<=beta<1
    mid_offset=alpha+B-beta
    low_offset=beta+C
    assert mid_offset.denominator==low_offset.denominator==1
    um=alpha*(Q-1);vm=beta*(Q-1)
    assert um.denominator==vm.denominator==1
    T=1
    while True:
        tailQ=Q**T
        mlow=alpha*(tailQ-1)+mid_offset
        nlow=beta*(tailQ-1)+low_offset
        if 0<=mlow<tailQ and 0<=nlow<tailQ:break
        T+=1
    u=str(int(um)).zfill(L)
    v=str(int(vm)).zfill(L)
    mlow=str(int(mlow)).zfill(L*T)
    nlow=str(int(nlow)).zfill(L*T)
    def evaluate(j):
        word=str(H)+u*j+mlow+v*j+nlow
        index=(a*Q**(shift+T+j)+b)//d
        assert index>=0 and int(word)==index*(index+1)//2
        return integer_delta(word)
    vals=[evaluate(j) for j in (1,2,3)]
    # Interpolate D_j=A2*Z²+A1*Z+A0, Z=Q^(j-1).
    left=F(vals[1]-vals[0],Q-1)
    right=F(vals[2]-vals[1],Q*Q-Q)
    A2=(right-left)/(Q*Q-1)
    A1=left-(Q+1)*A2
    A0=vals[0]-A1-A2
    assert A2*Q**6+A1*Q**3+A0==evaluate(4)
    rootlead=rational_root(8*A2)
    root0=(4*A1/rootlead if rootlead else None)
    success=rootlead is not None and rootlead>0 and root0*root0==8*A0+1
    assert A2/Q**(2*(shift+T+1))==real_endpoint(a,d)
    return dict(valid=True,a=a,b=b,d=d,L=L,base=Q,first_exponent_in_base_Q=shift+T+1,
                derivative_coefficients=[str(c) for c in (A0,A1,A2)],
                square_identity=success,centered_root_coefficients=([str(root0),str(rootlead)] if success else []))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('a',type=int);p.add_argument('d',type=int);p.add_argument('--b',type=int)
    p.add_argument('--period',type=int)
    args=p.parse_args()
    if args.b is None:
        gamma=real_endpoint(args.a,args.d);root=rational_root(8*gamma)
        print(json.dumps(dict(gamma=str(gamma),centered_output_slope=(str(root) if root is not None else None))))
    else:
        print(json.dumps(full_candidate(args.a,args.b,args.d,args.period),indent=2))
