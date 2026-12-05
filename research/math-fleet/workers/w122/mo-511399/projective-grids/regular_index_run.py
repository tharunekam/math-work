"""Choose a period for each regular-index residue set and certify forbidden heights."""
import argparse,json,subprocess
from pathlib import Path
from sympy import factorint,primerange
from free_index_congruence import solve
base=Path(__file__).resolve().parent
def vanishes(n,p,k):
    d=n*n-1;x,y=1,0;a,b=n,1
    while k:
        if k%2:x,y=(x*a+d*y*b)%p,(x*b+y*a)%p
        a,b=(a*a+d*b*b)%p,2*a*b%p;k//=2
    return y%p==0
def periods(n,limit):
    out=[]
    for pp in primerange(3,limit+1):
        p=int(pp);d=n*n-1
        if d%p==0:order=p
        else:
            order=p-(1 if pow(d,(p-1)//2,p)==1 else -1)
            for z in factorint(order):
                while order%z==0 and vanishes(n,p,order//z):order//=z
        assert vanishes(n,p,order)
        out.append(order)
    return out
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('height',type=int);arg.add_argument('--prime-limit',type=int,default=12000)
    a=arg.parse_args()
    for n in range(2,6):
        orders=periods(n,a.prime_limit)
        for i,j in [(1,3),(1,4),(2,3),(3,4)]:
            z=solve(n,i,j);P=z['period'];R=z['residues']
            mult=range(1,min(1400//len(R),10000000//P)+1)
            M=max((P*k for k in mult),key=lambda m:(sum(m%r==0 for r in orders),-m))
            tag=f'all-index-{a.height}-{n}-{i}-{j}'
            args=[n,*z['ab'],P,M,a.prime_limit,a.height,*R]
            with (base/(tag+'.hits')).open('w') as f,(base/(tag+'.log')).open('w') as log:
                subprocess.run([str(base/'pell-index-masks'),*map(str,args)],stdout=f,stderr=log,check=True)
            hits=(base/(tag+'.hits')).read_text().splitlines()
            print(json.dumps(dict(n=n,i=i,j=j,period=M,prime_count=sum(M%r==0 for r in orders),surviving=len(hits),heights=[int(v.split()[0]) for v in hits] if len(hits)<=4 else None),separators=(',',':')),flush=True)
