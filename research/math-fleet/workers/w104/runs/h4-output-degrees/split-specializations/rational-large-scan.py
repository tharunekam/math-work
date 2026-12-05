"""Memory-bounded logarithm tables for the full positive rational search."""
import argparse,csv,math,runpy
from array import array
from pathlib import Path
from functools import cache
ROOT=Path(__file__).resolve().parent
S=runpy.run_path(str(ROOT/'rational-simple-witness.py'))
@cache
def field(m):
    q=1<<m;N=q-1;fs=list(S['primes'](N))
    f=next(f for f in range(q+1,2*q,2) if S['power'](2,N,f)==1 and all(S['power'](2,N//p,f)!=1 for p in fs))
    logs=array('I',[0])*q;exps=array('I',[0])*N;x=1
    for i in range(N):
        if (i and x==1) or x==0:raise ArithmeticError
        logs[x]=i;exps[i]=x;x<<=1
        if x&q:x^=f
    assert x==1
    return f,logs,exps
@cache
def witness(m,d,c):
    N=(1<<m)-1;f,logs,exps=field(m);bucket={}
    for x in range(2,N+1,2):
        u,v=logs[x],logs[x^1]
        if (u-v)*c%N==0:continue
        y=exps[d*u%N]^exps[d*v%N];xs=bucket.setdefault(y,[]);xs.append(x)
        if len(xs)==3:return [m,f,y,*xs]
def search(a,b,maxm):
    C=b*math.lcm(S['order'](a),S['order'](b))
    for m in range(3,maxm+1):
        if 2%math.gcd(m,C):continue
        N=(1<<m)-1
        if math.gcd(b,N)!=1:continue
        hit=witness(m,a*pow(b,-1,N)%N,math.gcd(a-b,N))
        if hit:return [a,b,C,*hit]
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--upper',type=int,default=1023);p.add_argument('--lower',type=int,default=257);p.add_argument('--maxm',type=int,default=23);args=p.parse_args()
    header='a b constant_multiple field_degree binary_modulus output x1 x2 x3'.split()
    missing=[];rows=0
    for lo in range(args.lower,args.upper+1,128):
        hi=min(lo+126,args.upper)
        out=ROOT/f'rational-witnesses-{lo}-{hi}.csv'
        with out.open('w',newline='') as file:
            cw=csv.writer(file,lineterminator='\n');cw.writerow(header)
            for a in range(lo,hi+1,2):
                if a%3==0:continue
                for b in range(5,a,2):
                    if b%3==0 or math.gcd(a,b)!=1:continue
                    r=search(a,b,args.maxm)
                    if r:cw.writerow(r);rows+=1
                    else:missing.append((a,b))
        print(lo,hi,'cumulative total',rows,'missing',missing,flush=True)
