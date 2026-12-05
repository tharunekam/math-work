"""Two-pass search for repeated marks; a Bloom prefilter never removes an actual repeat."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
import regular_fraction as rf
from pell_fibers import factors

@lru_cache(maxsize=4096)
def divs(n):
    cur=[1]
    for p,e in factors(n).items():cur=[d*p**j for d in cur for j in range(e+1)]
    return cur

def models(maxm,maxq,maxz):
    for m in range(1,maxm+1):
        for q in range(1,maxq+1):
            if m==q or gcd(m,q)!=1:continue
            h=m-q; ads=divs(abs(h))
            for z in rf.norm_z(m,q,maxz):
                for x in divs(z):
                    b=z//x
                    for a in ads:
                        if a==b or gcd(a,b)!=1:continue
                        t,rem=divmod(q*x-h//a,m)
                        if rem or t<=0 or t==x:continue
                        if a>b and a*x<=maxz:
                            g=gcd(1+b*x,1+b*t)
                            if (1+b*x)//g<=maxm and (1+b*t)//g<=maxq:continue
                        yield (min(a,b),max(a,b),t),x

def scan(maxm,maxq,maxz,out,small=False):
    bits=bytearray(2**25);mask=8*len(bits)-1;keep=set();emitted=0
    for key,x in models(maxm,maxq,maxz):
        h=hash(key);k=hash((key[2],key[0],key[1]));i=h&mask;j=k&mask;z=(h+k)&mask
        bi=1<<(i&7);bj=1<<(j&7);bz=1<<(z&7)
        if bits[i>>3]&bi and bits[j>>3]&bj and bits[z>>3]&bz: keep.add(key)
        bits[i>>3]|=bi;bits[j>>3]|=bj;bits[z>>3]|=bz;emitted+=1
    del bits
    print('first pass',emitted,'prefilter keys',len(keep),flush=True)
    groups={key:{} for key in keep}
    for key,x in models(maxm,maxq,maxz):
        if key not in groups:continue
        a,b,t=key;c=a+b+a*b*t;value=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(value);assert y*y==value and x not in groups[key]
        groups[key][x]=y
    hist=Counter(); nretain=0
    with Path(out).open('w') as outfp:
        for (a,b,t),marks in sorted(groups.items()):
            if len(marks)<2:continue
            c=a+b+a*b*t;y0=(1+a*t)*(1+b*t);assert y0*y0==(1+a*t)*(1+b*t)*(1+c*t)
            marks[t]=y0;hist[len(marks)]+=1;nretain+=1
            print(json.dumps([[a,b,c],t,sorted(marks.items())],separators=(',',':')),file=outfp)
            if len(marks)>=6: print('SIX',a,b,c,sorted(marks.items()),flush=True)
    print('m,q,z',maxm,maxq,maxz,'unique incidences',emitted,'three-or-more',nretain,'counts',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':scan(*map(int,sys.argv[1:4]),sys.argv[4])
