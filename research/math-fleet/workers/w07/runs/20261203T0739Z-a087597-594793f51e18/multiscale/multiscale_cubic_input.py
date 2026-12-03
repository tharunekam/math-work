"""Check the complete quadratic output square for a cubic input index (a*z^3+b*z+e)/3."""
from collections import Counter
import argparse,json
from math import isqrt
from pathlib import Path
from multiscale import heads,tails
from multiscale_exact import qi,local_q


def search(bmax,emax):
    hs=[h for h in heads(bmax) if h[0]%2==0 and h[1]%10==0]
    es=[(e,y) for e,y in tails(emax) if e%5==1]
    count=Counter(heads=len(hs),tails=len(es))
    found=[]
    for a,b,sg,v in hs:
        y2=2*v
        for e,y0 in es:
            # The top boundary is approached from the sign of its next coefficient.
            if (2*e+3)*sg<0 or (a+b+e)%3:continue
            count['paired']+=1
            C=[e*(e+3)//2,b*(2*e+3)//2,b*b//2,a*(2*e+3)//2,a*b,0,a*a//2]
            q3=qi(C,3)
            if q3%(5*v):continue
            y1=q3//(5*v)
            q1=qi(C,1)
            for signed in (y0,-y0):
                if 2*q1!=5*y1*signed:continue
                count['linear_and_cubic_match']+=1
                q2=qi(C,2)
                if 4*q2!=5*(2*signed*y2+y1*y1):continue
                row=dict(a=a,b=b,e=e,y=[signed,y1,y2],q=[10*(y0*y0-1)//8]+[qi(C,i) for i in range(1,5)])
                found.append(row)
                print('IDENTITY',row,flush=True)
    return dict(bmax=bmax,emax=emax,counts=dict(count),solutions=found)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--b',type=int,required=True)
    p.add_argument('--e',type=int,required=True)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    result=search(args.b,args.e)
    print(result,flush=True)
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
