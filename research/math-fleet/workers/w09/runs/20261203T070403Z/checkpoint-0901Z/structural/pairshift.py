"""Exact derivative quotient after a minimum shift and one pair difference.

For the original unscaled F, Q=(d_a F-d_b F)/(a-b).  Set the smallest
variable to z, a=z+u, b=z+u+v, and every remaining variable to z+w_i.
This computes 2^n*n^(2n-2)*Q using a factored derivative identity.
The output is an exploratory exact-integer check, not a general theorem.
"""
import argparse,json,time
from functools import reduce
from operator import mul
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ


def polynomial(n,others_chain=False):
    names=['z','u','v']+['w'+str(i) for i in range(n-3)]
    generated=ring(','.join(names),ZZ)
    R=generated[0]
    z,u,v,*ws=generated[1:]
    a=z+u;b=z+u+v
    other=[z]
    partial=R.zero
    for w in ws:
        partial=partial+w if others_chain else w
        other.append(z+partial)
    m=2*n-2
    def prod(xs):return reduce(mul,xs,R.one)
    def h(k):return sum((a**i*b**(k-i) for i in range(k+1)),R.zero)
    t=a*b;P=prod(other)
    T=a**n+b**n+sum((c**n for c in other),R.zero)
    otherprod=[prod(other[:i]+other[i+1:]) for i in range(n-2)]
    factors=[c**m+t**2*p**2 for c,p in zip(other,otherprod)]
    H=prod(factors)
    Hprime=sum((p**2*prod(factors[:i]+factors[i+1:])
                for i,p in enumerate(otherprod)),R.zero)
    B=t**m+P**2*(a**(2*n)+b**(2*n))+t**2*P**4
    positive_lhs=2**n*m*n*h(n-2)*T**(m-1)
    rhs_quotient=(-m*t**(m-1)+2*n*P**2*h(m)-2*t*P**4)*H-2*t*B*Hprime
    Q=positive_lhs-n**m*rhs_quotient
    return names,Q


def audit(n,others_chain=False):
    started=time.monotonic()
    names,Q=polynomial(n,others_chain)
    negative=[{'exponents':powers,'coefficient':int(c)} for powers,c in Q.items() if c<0]
    return {'n':n,'others_chain':others_chain,'variables':names,'degree':n*(2*n-2)-2,'terms':len(Q),
            'negative_count':len(negative),'negative_examples':negative[:20],
            'seconds':round(time.monotonic()-started,3)}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',nargs='+',type=int)
    p.add_argument('--others-chain',action='store_true')
    args=p.parse_args()
    for n in args.n:print(json.dumps(audit(n,args.others_chain)),flush=True)
