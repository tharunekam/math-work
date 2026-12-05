"""Prove a norm orbit cannot give an integer input by periodic residue sieves."""
from math import gcd,lcm,isqrt,prod
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import json,sys
from flint import fmpz
from sympy import primerange,factorint
from long_pell import long_records
from stream_unit import stream_unit
root=Path(__file__).resolve().parent

@lru_cache(maxsize=512)
def squares(p):return {x*x%p for x in range(p)}

def periodic(abc,ds,h,g,D,E,F,u,v,p):
    t=h
    while t%p==0:t//=p
    vpart=h//t;mod=p*vpart
    step=(E%mod,F%mod);initial=x,y=u%mod,v%mod
    residues=[];inv=pow(t,-1,p);s=squares(p)
    for n in range(12500):
        if (x-g)%vpart==0:
            xx=(x-g)//vpart*inv%p
            valid=True
            for a,d in zip(abc,ds):
                w=(1+a*xx)%p
                if (w!=0 if d%p==0 else w*d%p not in s):valid=False;break
            if valid:residues.append(n)
        x,y=(x*step[0]+D*y*step[1])%mod,(x*step[1]+y*step[0])%mod
        if (x,y)==initial:return n+1,tuple(residues)
    return None

def eliminate(tables):
    if any(not rs for p,k,rs in tables):
        return [next(p for p,k,rs in tables if not rs)],1
    select=sorted((len(rs)/k,p,k,tuple(rs)) for p,k,rs in tables if len(rs)<k)
    for L in (24,60,120,252,360,504,840,1260,2520,5040,7560,10080,27720,55440,83160,110880,360360,720720,1441440,2162160,4324320,6486480):
        live=None;used=[]
        for _,p,k,rs in select:
            if L%k:continue
            field=sum(1<<r for r in rs);width=k
            while width<L:
                field|=field<<width;width*=2
            if width!=L:field&=(1<<L)-1
            live=field if live is None else (live&field)
            used.append(p)
            if not live:return used,L
    return None

def sieve_legs(abc,ds,leg,budget=650,solver=long_records):
    bound,D,i,j=leg;E,F,period=stream_unit(D,4*bound+100);a,b=abc[i],abc[j]
    k=b-a;h=2*a*b;g=a+b
    limit=int(((fmpz(k)**2*(fmpz(E)+1))//2).isqrt());seeds={(k,0)}
    for u,v in solver(D,k,factorint(k),limit):seeds.update(((u,v),(u,-v)))
    print('SEEDS',D,period,E.bit_length(),len(seeds),flush=True)
    prime_list=sorted(set(primerange(2,budget+1))|{int(q) for q in factorint(h) if q<5000})
    proof=[];miss=[]
    for index,(u,v) in enumerate(sorted(seeds)):
        calls=[]
        for p in prime_list:
            if (res:=periodic(abc,ds,h,g,D,E,F,u,v,p)) is not None:
                calls.append((int(p),*res))
                if not res[1]:break
        found=eliminate(calls)
        if found:
            pp,L=found;used=[[p,k,list(rs)] for p,k,rs in calls if p in pp]
            proof.append([index,L,used])
        else:miss.append(index)
    print('SIEVED',len(proof),'/',len(seeds),'MISSING',miss,flush=True)
    return dict(abc=abc,squarefree=ds,D=D,pair=[i,j],period=period,unit_bits=E.bit_length(),seeds=len(seeds),proof=proof,surviving=miss,budget=budget)

def wide(idx,j):
    r=json.loads((root/f'wide-paired-{idx}.json').read_bytes());a=r['abc'];ds=r['classes'][j]['squarefree']
    h=next(x for i,k,x in json.loads((root/f'wide-estimate-{idx}.json').read_bytes()) if (i,k)==(idx,j))
    est,D=h[0];i,k=next((i,k) for i,k in combinations(range(3),2) if prod(p for p,e in factorint(a[i]*a[k]*ds[3-i-k]).items() if e%2)==D)
    out=sieve_legs(a,ds,(est,D,i,k));(root/f'wide-orbit-sieve-{idx}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':wide(*map(int,sys.argv[1:]))
