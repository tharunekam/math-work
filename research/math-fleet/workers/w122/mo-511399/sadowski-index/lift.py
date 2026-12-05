"""Certify divisibility of the distance from each surviving Sadowski index."""
import argparse
import json
from math import gcd,lcm
from pathlib import Path
from sympy import primerange, factorint

ROOT=Path(__file__).resolve().parent
K=2520


def mult(v,w,p):
    a,b=v;c,d=w
    return ((a*c+33*b*d)%p,(a*d+b*c)%p)


def power(base,e,p):
    acc=(1,0)
    while e:
        if e&1: acc=mult(acc,base,p)
        base=mult(base,base,p)
        e//=2
    return acc


def initial_rows():
    table=[]
    for seed in (4,47):
        src=json.loads((ROOT/f'seed-{seed}.json').read_text())
        for x,js in src['surviving']:
            for j in js:
                t,s=src['seed']
                for _ in range(j):t,s=1057*t+184*s+736,6072*t+1057*s+4232
                z=[t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
                   (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
                assert z.count(x)==1
                table.append((seed,x,j,z.index(x),33*t+23,s))
    return table


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--prime-bound',type=int,default=200000)
    ap.add_argument('--max-period',type=int,default=400)
    ap.add_argument('--output',default='lift.json')
    args=ap.parse_args()
    rows=initial_rows()
    by_period={}
    for p in primerange(5,args.prime_bound+1):
        if p==11:continue
        base=power((1057,184),K,p)
        if base==(1,0):continue
        chi=pow(33,(p-1)//2,p)
        total=p-1 if chi==1 else p+1
        r=total//gcd(total,K)
        for f in factorint(r):
            while r%f==0 and power(base,r//f,p)==(1,0):r//=f
        if r>args.max_period or len(factorint(r))!=1:continue
        assert r>1 and power(base,r,p)==(1,0)
        slots=by_period.setdefault(r,[[(1<<r)-1,[]] for row in rows])
        if all(mask==1 for mask,_ in slots):continue
        inv33=pow(33,-1,p)
        for i,(seed,x,j,section,u,v) in enumerate(rows):
            mask,primes=slots[i]
            if mask==1:continue
            state=(u%p,v%p)
            surviving=0
            for n in range(r):
                if mask&(1<<n):
                    t=(state[0]-23)*inv33%p
                    value=(1+x)*(1+x*(12*t+7))*(1+x*(12*t*t+19*t+8))%p
                    if value==0 or pow(value,(p-1)//2,p)==1:surviving|=1<<n
                state=mult(state,base,p)
            assert state==(u%p,v%p) and surviving&1
            if surviving!=mask:slots[i]=[surviving,primes+[p]]
    result=[]
    for i,row in enumerate(rows):
        qps=[[r,v[i][1]] for r,v in sorted(by_period.items()) if v[i][0]==1]
        L=lcm(*[q for q,_ in qps])
        result.append(dict(seed=row[0],x=row[1],j0=row[2],known_section=row[3],rest_modulus=L,
                           necessary_index_modulus=K*L,singleton_certificates=qps))
        print(row[:3],K*L,flush=True)
    (ROOT/args.output).write_text(json.dumps(dict(prime_bound=args.prime_bound,max_period=args.max_period,
               common_period=K,rows=result),indent=1)+'\n')

if __name__=='__main__':main()
