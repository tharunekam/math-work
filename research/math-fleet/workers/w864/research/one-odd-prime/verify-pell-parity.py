"""Enumerate primitive solutions of z²−(t²−64)q²=t by continued fractions modulo eight."""
import argparse
from math import isqrt
import json

def least_prime_factors(limit):
    least=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if least[p]==p:
            for k in range(p*p,limit+1,p):
                if least[k]==k: least[k]=p
    return least

def eligible(t,least):
    for value,modulus,classes in [(t,4,{1}), (t-8,8,{1,7}), (t+8,8,{1,3})]:
        while value>1:
            p=least[value]
            if p%modulus not in classes: return False
            while value%p==0: value//=p
    return True

def norm_hits(t):
    D=t*t-64
    root=isqrt(D)
    assert root*root<D
    m,den,a,sign=0,1,root,1
    q,previous=1,0
    initial=None
    steps=hits=bad=intermediate=0
    while True:
        new_m=a*den-m
        assert (D-new_m*new_m)%den==0
        new_den=(D-new_m*new_m)//den
        next_a=(root+new_m)//new_den
        state=(new_m,new_den,sign,q,previous)
        if initial is None: initial=state
        elif initial==state: break
        steps+=1
        # The norm of h times this convergent plus its predecessor is
        # N*h²+2*C*h+sign*den. The mixed determinant identity gives C²−N*sign*den=D.
        N,C=-sign*new_den,sign*new_m
        disc=D+N*t
        if disc>=0 and isqrt(disc)**2==disc:
            for square_root in {isqrt(disc),-isqrt(disc)}:
                h,rem=divmod(-C+square_root,N)
                if rem==0 and 1<=h<=next_a:
                    assert N*h*h+2*C*h+sign*den==t
                    hits+=1
                    bad+=int((h*q+previous)%8==4)
                    intermediate+=int(h<next_a)
        m,den,a,sign=new_m,new_den,next_a,-sign
        q,previous=(next_a*q+previous)%8,q
    return steps,hits,bad,intermediate

def main(limit):
    least=least_prime_factors(limit+8)
    stats={"limit":limit,"eligible":0,"represented":0,"denominator_four_mod_eight":0,
           "combined_states":0,"proper_intermediate_hits":0}
    for t in range(25,limit+1,24):
        if not eligible(t,least): continue
        steps,hits,bad,intermediate=norm_hits(t)
        stats["eligible"]+=1
        stats["represented"]+=int(hits>0)
        stats["denominator_four_mod_eight"]+=bad
        stats["combined_states"]+=steps
        stats["proper_intermediate_hits"]+=intermediate
    assert stats["denominator_four_mod_eight"]==0
    print(json.dumps(stats,indent=2))
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",type=int,nargs="?",default=100000)
    main(parser.parse_args().limit)
