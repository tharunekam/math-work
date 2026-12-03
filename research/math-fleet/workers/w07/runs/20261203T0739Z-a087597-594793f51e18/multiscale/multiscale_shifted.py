from collections import Counter,defaultdict
from itertools import product
import argparse,json
from math import isqrt
from pathlib import Path
from multiscale import tails, DIGIT, leading
from multiscale_exact import local_q,coefficients,qi,signal


def search(bmax,dmax,emax,shift):
    alphabet=[u*10**shift for u in (1,2,4)]
    for a,u in zip(alphabet,(1,2,4)):
        DIGIT[a]=DIGIT[u]
    hs=[(a,b,sg,v) for a in alphabet for b in range(-bmax+bmax%10,bmax+1,10) if b
        for sg in (-1,1) for v,_ in [leading(a,b,sg)] if v]
    es=tails(emax)
    count=Counter(heads=len(hs),tails=len(es))
    low=defaultdict(lambda: defaultdict(list))
    for e,y0 in es:
        c0=e*(e+3)//2
        for d in range(-dmax+dmax%10,dmax+1,10):
            if not d:continue
            c1=d*(2*e+3)//2
            q1=local_q((-c0-c1)%9,c1,signal(c0))
            num=2*q1
            den=5*y0
            if num%den==0:
                low[signal(d),(-e-d)%3][d].append((e,y0,num//den))
                count['lower_divisible']+=1
    solutions=[]
    middle_matches=[]
    for a,b,sg,v in hs:
        y3=2*v
        r5=(a*a//2+a*b)%9
        for d,offsets in low[sg,(a+b)%3].items():
            c5=a*d
            possible=[local_q(r5,c5,+1)]
            if (r5+c5)%9==0:possible.append(local_q(r5,c5,-1))
            if all(p%(5*v) for p in possible):continue
            for e,y0,abs_y1 in offsets:
                C=coefficients(a,b,d,e)
                q5=qi(C,5)
                if q5%(5*v):continue
                y2=q5//(5*v)
                count['end_divisible']+=1
                q4=qi(C,4)
                for sign in (1,-1):
                    y1=abs_y1*sign
                    if 4*q4!=5*(y2*y2+2*y1*y3):continue
                    count['fourth_exact']+=1
                    y0s=y0*sign
                    q2=qi(C,2)
                    q3=qi(C,3)
                    middle_matches.append(dict(a=a,b=b,d=d,e=e,y=[y0s,y1,y2,y3],
                                               residual2=4*q2-5*(y1*y1+2*y0s*y2),
                                               residual3=4*q3-10*(y0s*y3+y1*y2)))
                    if 4*q2!=5*(y1*y1+2*y0s*y2):continue
                    count['second_exact']+=1
                    q3=qi(C,3)
                    if 4*q3!=5*(2*y0s*y3+2*y1*y2):continue
                    count['cubic_identity']+=1
                    row=dict(a=a,b=b,d=d,e=e,y=[y0s,y1,y2,y3],q=[10*(y0*y0-1)//8]+[qi(C,j) for j in range(1,7)])
                    solutions.append(row)
                    print('IDENTITY',row,flush=True)
    return dict(bounds=dict(b=bmax,d=dmax,e=emax,shift=shift),counts=dict(count),solutions=solutions,middle_matches=middle_matches)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in 'bde':p.add_argument('--'+k,type=int,required=True)
    p.add_argument('--r',type=int,required=True)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    row=search(args.b,args.d,args.e,args.r)
    print(row,flush=True)
    Path(args.out).write_text(json.dumps(row,indent=2)+'\n')
