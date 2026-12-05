"""Check integral local obstructions on the prescribed squareclass triples."""
from math import prod
from sympy import primerange,factorint
from pathlib import Path
import json,sys
from prescribed_rank import root

def at_two(abc,ds):
    N=16;m=1<<N
    allowed=[{d*y*y%m for y in range(m//2+1)} for d in ds]
    return any(all((1+a*x)%m in s for a,s in zip(abc,allowed)) for x in range(m))

def odd(abc,ds,p):
    targets=[]
    for d in ds:
        e=int(d%p==0);u=d//(p if e else 1)
        targets.append((e,pow(u%p,(p-1)//2,p)))
    def visit(x,k,mod):
        active=[]
        for i,a in enumerate(abc):
            y=1+a*x;v=0
            while v<k and y%p==0:y//=p;v+=1
            if v==k:active.append(i)
            elif v%2!=targets[i][0] or pow(y%p,(p-1)//2,p)!=targets[i][1]:return False
        if len(active)<=1 and k:
            return not active or abc[active[0]]%p!=0
        if k>=18:return True
        forced=set()
        for i in active:
            if k%2==targets[i][0]:continue
            a=abc[i]
            if a%p==0:return False
            forced.add(-((1+a*x)//mod)*pow(a,-1,p)%p)
        if len(forced)>1:return False
        for j in (forced if forced else range(p)):
            if visit(x+j*mod,k+1,p*mod):return True
        return False
    return visit(0,0,1)

def check(idx):
    p=root/f'wide-paired-{idx}.json';r=json.loads(p.read_bytes());abc=r['abc'];a,b,c=abc
    primes=list(primerange(3,100))+sorted(set(factorint(abs(a*b*c*(a-b)*(a-c)*(b-c))))-set(primerange(2,100)))
    rows=[]
    for j,z in enumerate(r['classes']):
        d=z['squarefree'];bad=[]
        if not at_two(abc,d):bad.append(2)
        for q in primes:
            if not odd(abc,d,q):bad.append(int(q))
        rows.append([j,d,bad]);print(idx,j,bad,flush=True)
    (root/f'wide-integral-local-{idx}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
if __name__=='__main__':
    for i in map(int,sys.argv[1:]):check(i)
