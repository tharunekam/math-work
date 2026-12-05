"""Small-field smooth triples for finite ranges of positive integer exponents."""
from pathlib import Path
import sys,math,csv,runpy
from functools import cache
ROOT=Path(__file__).resolve().parent
R=runpy.run_path(str(ROOT/'rational-large-scan.py'))
def factor_table(n):
    spf=list(range(n+1))
    for i in range(2,math.isqrt(n)+1):
        if spf[i]!=i:continue
        for j in range(i*i,n+1,i):
            if spf[j]==j:spf[j]=i
    return spf
def order_table(d,spf):
    factors=[];p=d
    while p>1:
        c=spf[p];factors.append(c)
        while p%c==0:p//=c
    t=d
    for c in factors:t=t//c*(c-1)
    phi=t;v=phi
    while v>1:
        c=spf[v]
        while v%c==0:v//=c
        while t%c==0 and pow(2,t//c,d)==1:t//=c
    return t
@cache
def witness(m,d,c):
    N=(1<<m)-1;f,logs,exps=R['field'](m);table={1:[0]}
    for x in range(2,N+1,2):
        u,v=logs[x],logs[x^1]
        if (u-v)*c%N==0:continue
        y=exps[d*u%N]^exps[d*v%N];xs=table.setdefault(y,[]);xs.append(x)
        if len(xs)==3:return [m,f,y,*xs]
def known(d):
    for k in range(2,d.bit_length()+1,2):
        if d in ((1<<k)+1,(1<<(2*k))-(1<<k)+1):return True
    return False
if __name__=='__main__':
    top=int(sys.argv[1]);maxm=int(sys.argv[2]);spf=factor_table(top);missing=[];positive=[];count=0
    with (ROOT/f'integer-witnesses-{top}.csv').open('w',newline='') as file:
        cw=csv.writer(file,lineterminator='\n');cw.writerow('d order field_degree binary_modulus output x1 x2 x3'.split())
        for d in range(5,top+1,2):
            if d%3==0:continue
            if known(d):positive.append(d);continue
            o=order_table(d,spf);hit=None
            for m in range(3,maxm+1):
                if 2%math.gcd(o,m):continue
                N=(1<<m)-1
                hit=witness(m,d%N,math.gcd(d-1,N))
                if hit:break
            if hit:cw.writerow([d,o,*hit]);count+=1
            else:missing.append(d)
    print(count,'smooth six-root witnesses; known positive:',positive,'unresolved:',missing,flush=True)
