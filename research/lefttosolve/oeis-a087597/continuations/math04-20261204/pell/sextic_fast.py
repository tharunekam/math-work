"""Accelerated sextic batch. It enumerates the same nonnegative candidates as sextic_signed.py."""
import argparse
import json
from collections import Counter
from inverse_cubic import high_rows,read_signed
from inverse_cubic_shifts import words,can_move
from inverse_high import reverse_jumps
from sextic_parameters_fast import candidate_interiors


def leading(b4,stats):
    hits=[]
    for r6,r2,d8,h in high_rows(b4):
        for d4 in range(10):
            B4,d6=read_signed(-r2*r2//8,d4)
            if B4%5:continue
            for c,b3,b1,b0 in candidate_interiors(B4//5,b4):
                y0=2*b0+1
                B1=5*y0*b1
                B2=5*(b1*b1-y0*c)
                B3=5*(y0*b3-2*b1*c)
                B6=5*(b3*b3-2*c*b4)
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
    p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int)
    a=p.parse_args();rows=[]
    for b in range(a.first,a.last+1):
        st=Counter();hits=leading(b,st)
        rows.append(dict(leading=b,counts=st,hits=hits))
    print(json.dumps(dict(scope=[a.first,a.last],other_coefficients_unrestricted=True,rows=rows),
                     separators=(',',':')))
