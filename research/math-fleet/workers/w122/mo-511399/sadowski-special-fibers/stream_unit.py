"""Recover a norm-one Pell unit with two constant-memory period passes."""
from math import isqrt
from flint import fmpz

def multiply(left,right):
    a,b,c,d=left;e,f,g,h=right
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def stream_unit(D,maxperiod):
    h=isqrt(D)
    if h*h==D:return None
    P,Q,t=0,1,h
    for period in range(1,maxperiod+1):
        P=Q*t-P;Q=(D-P*P)//Q;t=(h+P)//Q
        if t==2*h:break
    else:return None
    count=period*(2 if period%2 else 1);P,Q,t=0,1,h
    stack=[]
    for start in range(0,count,384):
        a,b,c,d=1,0,0,1
        for _ in range(min(384,count-start)):
            a,b,c,d=a*t+b,a,c*t+d,c
            P=Q*t-P;Q=(D-P*P)//Q;t=(h+P)//Q
        entry=tuple(map(fmpz,(a,b,c,d)));level=0
        while level<len(stack) and stack[level] is not None:
            entry=multiply(stack[level],entry);stack[level]=None;level+=1
        if level==len(stack):stack.append(entry)
        else:stack[level]=entry
    out=tuple(map(fmpz,(1,0,0,1)))
    for block in reversed(stack):
        if block is not None:out=multiply(out,block)
    E,_,F,_=out
    assert E*E-D*F*F==1 and F>0
    return int(E),int(F),period

if __name__=='__main__':
    from long_pell import large_unit
    from hashlib import sha256
    import json
    from pathlib import Path
    for D in range(2,400):
        if isqrt(D)**2!=D:assert large_unit(D,1000)==stream_unit(D,1000)
    report=json.loads(Path('wide-long-class-12235-7.json').read_bytes())
    for opt,rec in zip(report['options'],report['bound']['legs'],strict=True):
        E,F,p=stream_unit(opt[1],opt[-1]);assert p==opt[-1] and sha256(fmpz(E).str().encode()).hexdigest()==rec['unit_sha256']
    print('Verified every nonsquare up to 399 and both published long-unit digests',flush=True)
