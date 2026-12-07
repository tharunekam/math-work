"""Exact signed-output sextic construction with only b4 bounded; r1 is nonzero."""
import argparse
import json
from collections import Counter
from math import gcd,isqrt
from inverse_cubic import high_rows,read_signed
from inverse_cubic_shifts import words,can_move
from inverse_high import reverse_jumps


def leading(b4,stats):
    hits=[]
    for r6,r2,d8,h in high_rows(b4):
        for d4 in range(10):
            B4,d6=read_signed(-r2*r2//8,d4)
            if B4%5:continue
            W=B4//5
            for c in range(1,isqrt(W)+1):
                limit=(W-c*c-b4)*b4//(2*c)
                if limit<1:continue
                step=b4//gcd(b4,c)
                for b3 in range(step,isqrt(limit)+1,step):
                    b1=c*b3//b4
                    y0,rem=divmod(W-2*b1*b3-c*c,b4)
                    if rem or y0<=0 or not y0%2:continue
                    b0=(y0-1)//2
                    B1=5*y0*b1
                    B2=5*(b1*b1-y0*c)
                    B3=5*(y0*b3-2*b1*c)
                    B6=5*(b3*b3-2*c*b4)
                    if min(B2,B3,B6)<0:continue
                    stats['nonnegative_coefficient_solutions']+=1
                    stats['largest_terminal']=max(stats['largest_terminal'],b0)
                    for d7,e7 in reverse_jumps(10*b3*b4,d8):
                        r1,rem=divmod(-4*e7,r6)
                        if rem or r1%4 or not r1:continue
                        if not can_move(B6,d6,d7):continue
                        for e6,upper in words(B6,d6):
                            if upper!=d7:continue
                            r0,rem=divmod(-4*e6,r6)
                            if rem or r0<=0 or not r0%2:continue
                            stats['positive_odd_terminal_roots']+=1
                            for a0 in range(10):
                                actual,low=read_signed((9-8*a0-r0*r0)//8,a0)
                                if actual!=5*b0*(b0+1):continue
                                actual,d1=read_signed(-r0*r1//4,low)
                                if actual!=B1:continue
                                actual,d2=read_signed(-(r1*r1+2*r0*r2)//8,d1)
                                if actual!=B2:continue
                                if read_signed(-r1*r2//4,d2)!=(B3,d4):continue
                                sg=1 if r6>0 else -1
                                P=((sg*r0-3)//2,sg*r1//2,sg*r2//2,0,0,0,sg*r6//2)
                                assert sum(P)%3==0
                                hits.append(dict(S=(b0,b1,-c,b3,b4),P=P,units=a0,top=h))
    return hits


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--last',type=int,required=True)
    a=p.parse_args();stats=Counter();hits=[]
    for b in range(1,a.last+1):hits.extend(leading(b,stats))
    print(json.dumps(dict(leading_interval=[1,a.last],r1_nonzero=True,
                          all_other_coefficients_unrestricted=True,counts=stats,hits=hits),indent=2))
