"""Exact geometric sign test for F_a(V)=V^a P_a(1/V) over GF(2)(Y).
Requires Python 3 and SymPy. Usage: python signed-discriminant.py 33
"""
import argparse
import json
import sympy as sp

V, Y = sp.symbols("V Y")

def folded_bits(a):
    p0,p1=0,1
    for _ in range(1,a):
        p0,p1=p1,p1^(p0<<1)
    return p1

def packed_mod2(poly):
    return sum(1<<degree for (degree,),c in sp.Poly(poly,Y,domain=sp.ZZ).terms() if c%2)

def as_constant(numer,denom):
    # Find A(Y), c in GF(2), with N=A²+DA+cD².
    width=max(denom.bit_length()-1,(max(0,numer.bit_length()-1)+1)//2)
    dsq=sum(1<<(2*i) for i in range(denom.bit_length()) if denom>>i&1)
    basis={}
    def reduce(v):
        while v and (j:=v.bit_length()-1) in basis: v^=basis[j]
        return v
    for i in range(width+1):
        v=reduce((1<<(2*i))^(denom<<i))
        if v: basis[v.bit_length()-1]=v
    if not reduce(numer):return 0
    if not reduce(numer^dsq):return 1
    return None

def sign(a):
    h=(a+1)//2
    tags=folded_bits(a)
    powers=[a-i for i in range(tags.bit_length()) if tags>>i&1]
    E=Y+sum(V**(i//2) for i in powers if i%2==0)
    O=sum(V**(i//2) for i in powers if i%2)
    plus=sp.Poly(sp.resultant(E,O,V),Y,domain=sp.ZZ)
    minus=sp.Poly(sp.discriminant(Y+sum(V**i for i in powers),V),Y,domain=sp.ZZ)
    dif=plus*plus-minus
    assert all(int(z)%4==0 for z in dif.all_coeffs())
    num=sum(1<<i for (i,),z in dif.terms() if (int(z)//4)%2)
    den=packed_mod2(plus)
    assert den
    char=as_constant(num,den)
    mersenne=(a&(a+1))==0
    if char is not None: assert char==int(a%8 in (3,5))
    return {'a':a,'h':h,'constant_sign_character':char,
      'mersenne':mersenne,'berlekamp_numerator_bits':hex(num),'berlekamp_denominator_square_root_bits':hex(den),
      'even_generic':2*a if not mersenne else None,
      'odd_generic':2*a-(4 if char==1 else 0) if not mersenne else None}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('limit',type=int,nargs='?',default=33)
    args=p.parse_args()
    print(json.dumps([sign(a) for a in range(3,args.limit+1,2)],indent=2))
