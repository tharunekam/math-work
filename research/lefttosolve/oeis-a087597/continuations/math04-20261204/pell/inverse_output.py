"""Exact inversion of an integer output-index polynomial for genuine P/3 inputs."""
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
import argparse
import json


@lru_cache(None)
def jumps(word, old):
    """All (top digit, signed word) for the LSD-first decimal differences of word."""
    states=[(old,0)]
    place=1
    while word:
        word,delta=divmod(word,10)
        if delta:
            states=[(new,e+(new-a)*place) for a,e in states
                    for new in (a-delta,a+delta) if 0<=new<10]
        place*=10
    return tuple(states)


def coefficients(S):
    d=len(S)-1
    B=[0]*(2*d+1)
    for i,a in enumerate(S):
        B[i]+=a
        for j,b in enumerate(S): B[i+j]+=a*b
    return [5*b for b in B]  # B=10*T_S


def dec_power_ratio(pos,den):
    """Return j with pos/den=10^j, if it exists."""
    x,y=pos,den
    while x>y and x%10==0: x//=10
    while y>x and y%10==0: y//=10
    if x!=y:return None
    return len(str(pos))-len(str(den))


def solve(S):
    return [dict(S=S,**row) for row in solve_coefficients(coefficients(S))]


def solve_coefficients(B):
    if min(B)<0:return []
    d=len(B)-1
    answers=[]
    # For the second-highest root exponent u=d-t, its coefficient r_u
    # satisfies r_u*r_t=-4E_d.  Top digit fixes the possible r_t.
    top_pairs=set()
    for low in range(10):
        for top,e in jumps(B[d],low):
            if top not in (2,5,8):continue
            a={2:4,5:2,8:8}[top]
            while a<=4*abs(e):
                for rtop in (-a,a):
                    below,rem=divmod(-4*e,rtop)
                    if not rem:top_pairs.add((rtop,below))
                a*=10
    if not top_pairs:return []
    below_candidates={b for _,b in top_pairs}
    for initial in range(10):
        for old,E in jumps(B[0],initial):
            K=9-8*initial-8*E
            if K<=0:continue
            R0=isqrt(K)
            if R0*R0!=K:continue
            # Genuine top plateau: degree 2t>d, and t<=d.
            # Coefficients through t are forced by the low square expansion.
            for t in range(d//2+1,d+1):
                u=d-t
                if u==0 and R0 not in below_candidates:continue
                def descend(i,prev,root,signed):
                    if i>d:
                        if not prev or not root[t]:return
                        if any(sum(root[h]*root[j-h] for h in range(j-t,t+1))
                               for j in range(d+1,2*t)):return
                        c=dec_power_ratio(root[t]**2,8*prev)
                        if c is None:return
                        r=tuple(root if root[t]>0 else [-a for a in root])
                        p=tuple((a-(3 if j==0 else 0))//2 for j,a in enumerate(r))
                        assert all((a-(3 if j==0 else 0))%2==0 for j,a in enumerate(r))
                        assert sum(p)%3==0
                        answers.append(dict(P=p,top_digit=prev,c=c,
                                            initial=initial,signed_words=signed))
                        return
                    if i<=t:
                        known=sum(root[j]*root[i-j] for j in range(1,i))
                    else:
                        known=sum(root[j]*root[i-j] for j in range(i-t,t+1))
                    for digit,E in jumps(B[i],prev):
                        delta=-8*E-known
                        if i>t:
                            if delta==0:descend(i+1,digit,root,signed+[E])
                        else:
                            a,r=divmod(delta,2*R0)
                            if r or a%2:continue
                            if u<i<t and a!=0:continue
                            if i==u and a not in below_candidates:continue
                            if i==t and (a,root[u]) not in top_pairs:continue
                            descend(i+1,digit,root+[a],signed+[E])
                descend(1,old,[R0],[E])
    return answers


def search(dmax,coeff_max,terminal_max,terms,signed=False,dmin=1):
    hits=[]
    total=0
    feasible=0
    vals_scope=list(range(1,coeff_max+1))
    if signed:vals_scope += list(range(-coeff_max,0))
    for d in range(dmin,dmax+1):
        for nterm in range(1,min(terms,d)+1):
            for interior in combinations(range(1,d),nterm-1):
                exps=interior+(d,)
                if gcd(*exps)>1:continue
                for vals in product(vals_scope,repeat=nterm):
                    for c in range(terminal_max+1):
                        S=[c]+[0]*d
                        for e,a in zip(exps,vals):S[e]=a
                        total+=1
                        if min(coefficients(S))<0:continue
                        feasible+=1
                        hits.extend(solve(S))
    scope=dict(dmax=dmax,positive_coefficients_up_to=coeff_max,
                           terminal_index=[0,terminal_max],positive_terms_at_most=terms,
                           exponent_gcd=1,genuine_plateau=True)
    if signed:
        del scope['positive_coefficients_up_to']
        scope.update(signed_coefficient_absolute_bound=coeff_max,dmin=dmin)
    return dict(scope=scope, output_polynomials=total,nonnegative_differences=feasible,hits=hits)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=4)
    p.add_argument('--coefficient',type=int,default=3)
    p.add_argument('--constant',type=int,default=3)
    p.add_argument('--terms',type=int,default=2)
    p.add_argument('--signed',action='store_true')
    p.add_argument('--min-degree',type=int,default=1)
    a=p.parse_args()
    print(json.dumps(search(a.degree,a.coefficient,a.constant,a.terms,a.signed,a.min_degree),indent=2))
