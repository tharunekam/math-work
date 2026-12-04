"""Find every cubic for a fixed positive leading quadratic output-index coefficient."""
import argparse
import json
from collections import Counter,defaultdict
from math import isqrt
from inverse_cubic import high_rows,read_signed
from inverse_cubic_shifts import can_move,words


def per_leading(s2,min_terminal,stats):
    rows=high_rows(s2)
    if not rows:return []
    residues=defaultdict(list)
    modulus=2*s2
    for z in range(modulus):residues[z*z%modulus].append(z)
    hits=[]
    for r3,r1,d3,h in rows:
        for d1 in range(10):
            B2,d2=read_signed(-r1*r1//8,d1)
            if B2%5:continue
            W=B2//5-s2
            if W<=2*min_terminal*s2:continue
            #  s1² + 2*s0*s2 = W, so every s1 has one of the following residues.
            lim=isqrt(W-2*min_terminal*s2)
            for z in residues[W%modulus]:
                for s1 in range(z or modulus,lim+1,modulus):
                    s0=(W-s1*s1)//modulus
                    assert s0>=min_terminal
                    stats['square_congruence_solutions']+=1
                    stats['largest_terminal_tested']=max(stats['largest_terminal_tested'],s0)
                    B3=10*s1*s2
                    if not can_move(B3,d2,d3):continue
                    B1=5*(2*s0+1)*s1
                    if not any(can_move(B1,a,d1) for a in range(10)):continue
                    stats['middle_unsigned_paths']+=1
                    for e3,end in words(B3,d2):
                        if end!=d3:continue
                        r0,rem=divmod(-4*e3,r3)
                        if rem or r0<=0 or not r0%2:continue
                        if r0*r1%4:continue
                        for a0 in range(10):
                            e0=(9-8*a0-r0*r0)//8
                            b0,low=read_signed(e0,a0)
                            if b0!=5*s0*(s0+1):continue
                            if read_signed(-r0*r1//4,low)!=(B1,d1):continue
                            sg=1 if r3>0 else -1
                            P=((sg*r0-3)//2,sg*r1//2,0,sg*r3//2)
                            assert sum(P)%3==0
                            hits.append(dict(S=(s0,s1,s2),P=P,initial=a0,top=h))
    return hits


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--leading',type=int,required=True)
    p.add_argument('--min-terminal',type=int,default=0)
    a=p.parse_args();stats=Counter();hits=[]
    for s2 in range(1,a.leading+1):
        hits.extend(per_leading(s2,a.min_terminal,stats))
    print(json.dumps(dict(leading_interval=[1,a.leading],min_terminal=a.min_terminal,
                          terminal_upper_bound=None,other_natural_coefficients_unrestricted=True,
                          counts=stats,hits=hits),indent=2))
