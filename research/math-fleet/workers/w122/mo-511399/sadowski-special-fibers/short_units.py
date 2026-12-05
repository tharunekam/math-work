"""Find low-regulator Pell legs by an exact bounded continued-fraction period search."""
from math import isqrt
from itertools import combinations
from pathlib import Path
import json,sys,time
from paired_pell import *
def short_unit(D,maxperiod):
    a0=isqrt(D)
    if a0*a0==D:return None
    m=0;q=1;a=a0;period=[]
    for i in range(maxperiod):
        m=a*q-m;q=(D-m*m)//q;a=(a0+m)//q;period.append(a)
        if a==2*a0:break
    else:return None
    seq=([a0]+period[:-1]) if len(period)%2==0 else [a0]+period+period[:-1]
    z,x,v,y=0,1,1,0
    for a in seq:z,x=x,a*x+z;v,y=y,a*y+v
    assert x*x-D*y*y==1
    return x,y,len(period)
def scan(t,limit):
    S,abc,ds=data(t);units={};rows=[]
    for vv in ds:
        opts=[]
        for i,j in combinations(range(3),2):
            D=integer(mask(abc[i]*abc[j]*vv[3-i-j],S),S)
            if D not in units:units[D]=short_unit(D,limit)
            if units[D]:
                E,F,period=units[D];opts.append((E.bit_length(),D,i,j,period))
        opts.sort()
        rows.append(dict(squarefree=vv,options=opts))
    (root/f'short-units-{t}-{limit}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(t,len(rows),sum(len(r['options'])>=2 for r in rows))
    for j,v in sorted(enumerate(rows),key=lambda w:w[1]['options'][1][0] if len(w[1]['options'])>=2 else 10**20)[:12]:
        if len(v['options'])>=2:print(j,v['options'][:2])
if __name__=='__main__':scan(*map(int,sys.argv[1:]))
