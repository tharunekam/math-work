"""Search simultaneous digit-block insertions over all base-10 periods for slopes of bounded denominator."""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
from functools import lru_cache
import argparse,sys
from sympy import n_order
from math import lcm


@lru_cache(maxsize=100000)
def transform_prefix(anchor, numerator, denominator, digits=24):
    if numerator==denominator:
        return abs(anchor-9)*10**(digits-1)
    prev=anchor
    answer=0
    for _ in range(digits):
        cur,numerator=divmod(10*numerator,denominator)
        answer=10*answer+abs(prev-cur)
        prev=cur
    return answer


def ghost(m):
    s=str(m)
    return int(''.join(str(abs(ord(a)-ord(b))) for a,b in zip(s,s[1:])) or '0')


def check_seed(m,i,j,tmax,counts):
    out=ghost(m)
    precision=10**24
    for h in range(1,len(str(m))):
        # The units digit of V is b, hence alpha^2/(2*10^h) is 0 modulo 10.
        top_scale=10**h
        K=2**((h+3)//2)*5**((h+2)//2)
        H=m//top_scale
        for t in range(1,tmax+1):
            if gcd(t,10)!=1:continue
            step=K
            t2=t*t
            bot=isqrt(2*top_scale*H*t2-1)+1
            top=isqrt(2*top_scale*(H+1)*t2)
            for S in range(-(-bot//step)*step,top+1,step):
                if gcd(S,t)!=1:continue
                # input block fraction is V/(10^width-1)
                vden=2*top_scale*t2
                vnum=S*S-H*vden
                counts['slopes']+=1
                for l in range(h):
                    scale=10**l
                    L=m%scale
                    beta_num=i*t-S
                    uden=2*scale*t2
                    unum=L*2*t2-beta_num*(beta_num+t)
                    if unum<0 or unum>uden:continue
                    g=gcd(unum,uden)
                    un,ud=unum//g,uden//g
                    # U/(q-1) has denominator prime to 10 and U has anchor m_l.
                    a=m//scale%10
                    if gcd(ud,10)!=1 or (un+a*ud)%10:continue
                    gv=gcd(vnum,vden)
                    vn,vd=vnum//gv,vden//gv
                    b=H%10
                    if gcd(vd,10)!=1 or (vn+b*vd)%10:continue
                    counts['valid_input']+=1
                    # Use certified intervals for the infinite-period outputs.
                    vlo=transform_prefix(b,vn,vd)
                    ulo=transform_prefix(a,un,ud)
                    lead=out//top_scale
                    lo=isqrt(2*top_scale*(lead*precision+vlo)*precision)
                    hi=isqrt(2*top_scale*(lead*precision+vlo+1)*precision)+1
                    # function 2*T_(j-gamma) = (j-gamma)(j+1-gamma), convex.
                    ylo=j*precision-hi
                    yhi=j*precision-lo
                    pA=ylo*(ylo+precision)
                    pB=yhi*(yhi+precision)
                    ymin=-(precision**2)//4 if 2*ylo<= -precision <= 2*yhi else min(pA,pB)
                    ymax=max(pA,pB)
                    rhi=2*((out%scale)*precision-scale*ulo)*precision
                    rlo=rhi-2*scale*precision
                    if max(ymin,rlo)>min(ymax,rhi):continue
                    period=int(n_order(10,lcm(t,ud,vd))) if lcm(t,ud,vd)>1 else 1
                    if period>40000:
                        print('INTERVAL HIT, large period',m,l,h,S,t,period,flush=True)
                        continue
                    counts['interval_hit']+=1
                    q=10**period
                    inc=S*((q-1)//t)
                    x1=(i+inc)*(i+inc+1)//2
                    v1=8*ghost(x1)+1
                    r1=isqrt(v1)
                    if r1*r1!=v1 or r1//2<=j:continue
                    x2=(i+(q+1)*inc)*(i+(q+1)*inc+1)//2
                    y2=j+(q+1)*(r1//2-j)
                    if 2*ghost(x2)==y2*(y2+1):
                        print('WITNESS',m,l,h,S,t,period,un,ud,vn,vd,flush=True)
                        return True
    return False


if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='+')
    p.add_argument('--tmax',type=int,default=100)
    args=p.parse_args()
    seeds=sorted({int(line.split()[0]) for f in args.files for line in Path(f).read_text().splitlines() if line.strip()})
    counts=Counter()
    for k,m in enumerate(seeds):
        ri=isqrt(8*m+1)
        rj=isqrt(8*ghost(m)+1)
        if ri*ri!=8*m+1 or rj*rj!=8*ghost(m)+1:continue
        if check_seed(m,ri//2,rj//2,args.tmax,counts):break
    print('done',len(seeds),args.tmax,counts,flush=True)
