"""Reconstruct every remaining coefficient at a specified quintic top and s3."""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from math import gcd
from quintic_frontier import high_rows, exclusion, cutoff, upper_rational_root
from inverse_cubic import read_signed,low_rows
from inverse_high import reverse_jumps


def check_bottom(r,s,stop):
    r0,r1,r2,r3,r5=r
    s0,s1,s2,s3,s4=s
    groups=((r0*r1//4,5*(2*s0+1)*s1),
            ((r1*r1+2*r0*r2)//8,5*(s1*s1+(2*s0+1)*s2)),
            ((r0*r3+r1*r2)//4,5*((2*s0+1)*s3+2*s1*s2)))
    for a0 in range(10):
        B,d=read_signed((9-8*a0-r0*r0)//8,a0)
        if B!=5*s0*(s0+1):continue
        for signed,expected in groups:
            B,d=read_signed(-signed,d)
            if B!=expected:break
        else:
            if d==stop:return a0
    return None


def at_top(s4,s3,state,count):
    hits=[]
    r5,r3,upper7,top=state
    a,b=abs(r5),abs(r3)
    for upper6,e7 in reverse_jumps(10*s4*s3,upper7):
        r2,rem=divmod(-4*e7,r5)
        if rem or r2%20:continue
        if s4%4==0 and r2%8:continue
        count['group_7']+=1
        # From B4 <= 19|E4| and the uniform B6 bound for r1.
        K=F(19,40)*(r2*r2+F(40*b*s3*s3,a)+F(b**3,a))
        L=F(38*b*s4,a)
        limit=int((L+upper_rational_root(L*L+4*K))/2)
        for s2 in range(-limit,limit+1):
            if s2%2 or (s4%20==0 and a%5==0 and s2%5):continue
            B6=5*(s3*s3+2*s4*s2)
            if B6<0:continue
            for upper5,e6 in reverse_jumps(B6,upper6):
                r1,rem=divmod(-8*e6-r3*r3,2*r5)
                if rem or r1%20 or ((r1-r2)//4)%2:continue
                count['group_6']+=1
                for lower4 in range(10):
                    B4,upper4=read_signed(-(r2*r2+2*r1*r3)//8,lower4)
                    if B4%5:continue
                    W=B4//5-s2*s2
                    if W<s4:continue
                    if s3:
                        common=gcd(2*s3,2*s4)
                        if (W-s4)%common:continue
                        step=2*s4//common
                        start=((W-s4)//common * pow(2*s3//common,-1,step))%step
                        candidates=range(start,(W-s4)//(2*s3)+1,step)
                    else:
                        quotient,rem=divmod(W,s4)
                        if rem or quotient%2==0:continue
                        s0=(quotient-1)//2
                        candidates=set()
                        for r0,_,_ in low_rows(s0):
                            B5,d=read_signed(-r5*r0//4,upper4)
                            v,rem=divmod(B5,10*s4)
                            if not rem and d==upper5:candidates.add(v)
                    for s1 in candidates:
                        if (s1-r1//4)%2:continue
                        t,rem=divmod(W-2*s1*s3,s4)
                        if rem or t<=0 or t%2==0:continue
                        s0=(t-1)//2
                        B5=10*(s4*s1+s3*s2)
                        if B5<0:continue
                        count['central_unsigned']+=1
                        for trial_low,e5 in reverse_jumps(B5,upper5):
                            if trial_low!=upper4:continue
                            r0,rem=divmod(-4*e5-r2*r3,r5)
                            if rem or r0<=0 or r0%2==0:continue
                            count['central_signed']+=1
                            r=(r0,r1,r2,r3,r5);s=(s0,s1,s2,s3,s4)
                            a0=check_bottom(r,s,lower4)
                            if a0 is None:continue
                            sg=1 if r5>0 else -1
                            p=[(sg*r0-3)//2,sg*r1//2,sg*r2//2,sg*r3//2,0,sg*r5//2]
                            assert sum(p)%3==0
                            hits.append(dict(P=p,S=s,units=a0,top=top))
    return hits


def run(s4,s3_values):
    count=Counter();hits=[]
    for state in high_rows(s4):
        r5,r3,_,_=state
        if exclusion(s4,r5,r3):continue
        count['top_states']+=1
        bound=cutoff(s4,r5,r3)
        for s3 in s3_values:
            if s3<0 or s3>=bound or s3%2 or (s4%20==0 and r5%5==0 and s3%5):continue
            hits.extend(at_top(s4,s3,state,count))
    return dict(s4=s4,s3_values=list(s3_values),counts=dict(count),hits=hits,full_root_solved=bool(hits))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('s4',type=int)
    p.add_argument('s3',type=int,nargs='+')
    args=p.parse_args();print(json.dumps(run(args.s4,args.s3),indent=2))
