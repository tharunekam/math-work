"""Quartic plateau input with only the leading cubic output coefficient bounded."""
import argparse
import json
from collections import Counter
from math import gcd
from inverse_cubic import high_rows,read_signed
from inverse_high import reverse_jumps
from inverse_cubic_shifts import can_move,words


def per_leading(b3,stats):
    hits=[]
    for r4,r2,d6,top in high_rows(b3):
        for b2 in range(1,115*abs(r2)+1):
            B5=10*b2*b3
            for d5,e5 in reverse_jumps(B5,d6):
                r1,rem=divmod(-4*e5,r4)
                if rem or r1%4:continue
                for d3 in range(10):
                    B3,d4=read_signed(-r1*r2//4,d3)
                    if B3%5:continue
                    W=B3//5-b3
                    if W<=0 or W%2:continue
                    val=W//2
                    g=gcd(b2,b3)
                    if val%g:continue
                    mod=b3//g
                    base=((val//g)*pow(b2//g,-1,mod))%mod if mod>1 else 0
                    for b1 in range(base or mod,val//b2+1,mod):
                        b0=(val-b1*b2)//b3
                        assert b0>=0
                        stats['linear_coefficient_solutions']+=1
                        B4=5*(b2*b2+2*b1*b3)
                        if not can_move(B4,d4,d5):continue
                        y0=2*b0+1
                        B1=5*y0*b1
                        B2=5*(b1*b1+y0*b2)
                        if not any(can_move(B2,d,d3) for d in range(10)):continue
                        for e4,end in words(B4,d4):
                            if end!=d5:continue
                            r0,rem=divmod(-8*e4-r2*r2,2*r4)
                            if rem or r0<=0 or not r0%2:continue
                            stats['positive_odd_terminal_roots']+=1
                            stats['largest_positive_terminal_index']=max(
                                stats['largest_positive_terminal_index'],b0)
                            for a0 in range(10):
                                e0=(9-8*a0-r0*r0)//8
                                B0,low=read_signed(e0,a0)
                                if B0!=5*b0*(b0+1):continue
                                b,d1=read_signed(-r0*r1//4,low)
                                if b!=B1:continue
                                if read_signed(-(r1*r1+2*r0*r2)//8,d1)!=(B2,d3):continue
                                sg=1 if r4>0 else -1
                                P=((sg*r0-3)//2,sg*r1//2,sg*r2//2,0,sg*r4//2)
                                assert sum(P)%3==0
                                hits.append(dict(S=(b0,b1,b2,b3),P=P,units=a0,top=top))
    return hits


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,required=True)
    a=p.parse_args();stats=Counter();hits=[]
    for b in range(a.first,a.last+1):hits.extend(per_leading(b,stats))
    print(json.dumps(dict(leading_interval=[a.first,a.last],other_coefficients_unrestricted=True,
                          counts=stats,hits=hits),indent=2))
