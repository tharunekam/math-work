"""Partition all odd offsets below the uniform geometric threshold, at m>=6."""
from math import gcd
from pathlib import Path
import sys,runpy
root=Path(__file__).resolve().parent.parent
v=runpy.run_path(str(root/'fixed-cores-finite/verify.py'))
from functools import cache
@cache
def low(m):
    for a in range(3,1<<m,2):
        try:v['check_mod'](m,a);return a
        except AssertionError:pass
    raise ValueError(m)
def cases(upper):
    for h in range(5,upper+1,2):
        a=h-1
        while a%2==0:a//=2
        delta=27*h*(a-1) if h&(h+1)==0 else 9*(h-1)*(h+2*a)
        m=6
        while (1<<m)<delta**4:
            q=1<<m;d=q-h;M=q*q-1
            if d>0:
                if gcd(d,M)!=1:tag='nonunit'
                elif (label:=v['named'](2*m,d)):tag=label
                else:tag='search'
                yield m,h,tag
            m+=1
if __name__=='__main__':
    for m,h,tag in cases(int(sys.argv[1]) if len(sys.argv)>1 else 63):
        if tag=='search':print(m,h,low(m))
