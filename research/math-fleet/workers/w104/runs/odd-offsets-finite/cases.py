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
def cases(upper=255):
    for h in range(1,upper+1,2):
        m=6
        while (1<<m)<h**8:
            q=1<<m;d=q+h;M=q*q-1
            if gcd(d,M)!=1:tag='nonunit'
            elif (z:=v['named'](2*m,d)):tag=z
            elif (h+1)&h==0:tag='subfield Frobenius'
            elif (h-1)&(h-2)==0:tag='antipodal cubic'
            elif h==11:tag='q+11'
            else:tag='search'
            yield m,h,tag
            m+=1
if __name__=='__main__':
    for m,h,tag in cases(int(sys.argv[1]) if len(sys.argv)>1 else 255):
        if tag=='search':print(m,h,low(m))
