"""Finite search modulo decimal substitution at fixed terminal output index; all cubic shifts."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
from inverse_cubic import low_rows,read_signed
from inverse_cubic_shifts import val,divisors,can_move,words


def exact_check(s0,r0,low,a0,r3,s1,s2,d2,d3,top,stats):
    B1=5*(2*s0+1)*s1
    B2=5*(s1*s1+(2*s0+1)*s2)
    B4=5*s2*s2
    if not can_move(B4,d3,top):return []
    if not any(can_move(B1,low,d) and can_move(B2,d,d2) for d in range(10)):return []
    stats['full_unsigned_digit_paths']+=1
    hits=[]
    for e1,d1 in words(B1,low):
        r1,rem=divmod(-4*e1,r0)
        if rem or r1%4:continue
        if read_signed(-r1*r1//8,d1)!=(B2,d2):continue
        if read_signed(-r1*r3//4,d3)!=(B4,top):continue
        sg=1 if r3>0 else -1
        P=((sg*r0-3)//2,sg*r1//2,0,sg*r3//2)
        assert sum(P)%3==0
        hits.append(dict(S=(s0,s1,s2),P=P,a0=a0,top=top))
    return hits


def run_terminals(terminals):
    stats=Counter()
    hits=[]
    maxh=0
    # j=0,1 are already covered: replacing X by 10X increases j by three.
    for s0 in terminals:
        y0=2*s0+1
        for r0,low,a0 in low_rows(s0):
            stats['terminal_states']+=1
            w=1+val(y0,5)
            for top,lead in ((2,4),(5,2),(8,8)):
                for R in (-100*lead,100*lead):
                    lower=min(val(abs(R),2)-val(r0,2),val(abs(R),5)-val(r0,5))
                    upper=max(val(abs(R),2)-val(r0,2),val(abs(R),5)-val(r0,5))
                    for d2 in range(10):
                        B3,d3=read_signed(-r0*R//4,d2)
                        assert B3%10==0
                        M=B3//10
                        a,b=val(M,2),val(M,5)
                        core=M//(2**a*5**b)
                        lam=Fraction(r0*M*M,abs(R)*y0)
                        for U in divisors(core):
                            V=core//U
                            for direction in (2,5):
                                distance=0 if direction==2 else 1
                                while True:
                                    p0=distance if direction==2 else 0
                                    q0=distance if direction==5 else 0
                                    offset=-min(2*a-2*p0,1+2*b-2*q0)+min(p0,q0+w)
                                    nlo,nhi=lower+offset,upper+offset
                                    D=U**3*direction**(3*distance)
                                    lo_ratio=Fraction(D)*Fraction(10)**(-nhi)
                                    hi_ratio=Fraction(D)*Fraction(10)**(-nlo)
                                    stable=(2*a-2*p0<=1+2*b and p0>=w if direction==2
                                            else 1+2*b-2*q0<=2*a)
                                    if stable and ((direction==2 and hi_ratio<lam/19)
                                                   or (direction==5 and lo_ratio>19*lam)):
                                        break
                                    stats['normalized_valuation_distances']+=1
                                    maxh=max(maxh,distance)
                                    for n0 in range(nlo,nhi+1):
                                        ratio=Fraction(D)*Fraction(10)**(-n0)
                                        if not lam/19<=ratio<=19*lam:continue
                                        # Pick an exponent at which normalization has integer S1,S2,
                                        # nonnegative n, and all 2/5 factors needed to recover r1.
                                        amin=max(0,(-n0+2)//3,
                                                 (p0-n0-a+1)//2,(q0-n0-b+1)//2)
                                        m=amin+val(r0,5)+2
                                        n=n0+3*m
                                        p,q=p0+m,q0+m
                                        e2,e5=n+a-p,n+b-q
                                        assert min(n,p,q,e2,e5)>=0
                                        s1=U*2**p*5**q
                                        s2=V*2**e2*5**e5
                                        assert s1*s2==M*10**n
                                        stats['archimedean_primitive_profiles']+=1
                                        hits.extend(exact_check(s0,r0,low,a0,R*10**n,
                                                                s1,s2,d2,d3,top,stats))
                                    distance+=1
    return dict(terminal_indices=terminals,counts=stats,max_valuation_imbalance_examined=maxh,
                root_and_output_nonconstant_coefficients_unbounded=True,hits=hits)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--constant',type=int,default=2000)
    parser.add_argument('--source-seeds',nargs='*',default=[])
    a=parser.parse_args()
    terminals=set(range(a.constant+1))
    for path in a.source_seeds:
        for line in Path(path).read_text().split():
            m=int(line);digits=str(m)
            d=int(''.join(str(abs(int(x)-int(y))) for x,y in zip(digits,digits[1:])) or '0')
            x,y=isqrt(8*m+1),isqrt(8*d+1)
            assert x*x==8*m+1 and y*y==8*d+1
            terminals.add((y-1)//2)
    valid=[z for z in sorted(terminals) if low_rows(z)]
    ans=run_terminals(valid)
    ans.update(terminal_interval=[0,a.constant],distinct_terminal_indices_tested=len(terminals),
               extra_input_seed_files=[Path(p).name for p in a.source_seeds])
    print(json.dumps(ans,indent=2))
