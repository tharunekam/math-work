#!/usr/bin/env python3
"""Exact coefficient evaluator for the proposed rounded H2 inequality."""
from math import comb, factorial, lcm
from exact_coefficients import choose


def term_coefficient(levels,m,s,r,q):
    n=sum(levels)
    dp={(0,0):1}
    t_tail=m_tail=0
    remaining=n
    for t,a in zip(reversed(levels[1:]),reversed(m[1:])):
        remaining-=t;t_tail+=t
        ndp={}
        for (u,v),value in dp.items():
            for ds in range(max(0,s-u-remaining),min(t,s-u)+1):
                us=u+ds
                for dt in range(max(0,r-v-remaining),min(t,r-v)+1):
                    vt=v+dt
                    b=choose(q*t_tail+2*us+vt-m_tail,a)
                    if b:
                        key=(us,vt)
                        ndp[key]=ndp.get(key,0)+value*choose(t,ds)*choose(t,dt)*b
        dp=ndp;m_tail+=a
    return sum(value*choose(levels[0],s-u)*choose(levels[0],r-v)
               for (u,v),value in dp.items())


def evaluate_h2(levels,m):
    n=sum(levels);k=2*n-2
    if len(levels)!=len(m) or min(levels)<=0 or min(m)<0 or sum(m)!=k:
        raise ValueError('Invalid multiplicities or exponent profile')
    denominators=[]
    terms=[]
    for s in range(n):
        q,r=divmod(2*(n-1-s),n)
        denominators.append(comb(n,r))
        terms.append(term_coefficient(levels,m,s,r,q)*(2 if s==0 else 1))
    common=lcm(*denominators)
    right=sum(t*(common//d) for t,d in zip(terms,denominators))
    left=factorial(k)
    for a in m:left//=factorial(a)
    # Divide factorials together; successive exact divisions above are exact
    # because each prefix product of factorial denominators divides k!.
    suffix=n
    for t,a in zip(levels,m):
        left*=suffix**a;suffix-=t
    difference=(1<<n)*common*left - n**k*right
    return {'n':n,'levels':tuple(levels),'exponents':tuple(m),
            'lhs_integer_coefficient':left,'rhs_common_scaled_coefficient':right,
            'common_denominator':common,'scaled_difference':difference,
            'sign':(difference>0)-(difference<0)}


if __name__=='__main__':
    import argparse,json
    p=argparse.ArgumentParser();p.add_argument('--levels',required=True);p.add_argument('--exponents',required=True)
    a=p.parse_args()
    print(json.dumps(evaluate_h2(tuple(map(int,a.levels.split(','))),tuple(map(int,a.exponents.split(',')))),indent=2))
