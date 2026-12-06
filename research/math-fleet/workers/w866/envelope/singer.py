"""Construct cyclic Singer lines by powers of a cubic root over a finite field."""
from functools import cache
from pathlib import Path
import argparse, json

def factors(n):
    answer=[]
    p=2
    while p*p <= n:
        if n%p==0:
            answer.append(p)
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        answer.append(n)
    return answer

class Field:
    def __init__(self,p,k,h):
        self.p,self.k,self.q=p,k,p**k
        self.poly=self.digits(h)
    def digits(self,x):
        digits=[]
        for _ in range(self.k):
            x,y=divmod(x,self.p)
            digits.append(y)
        return digits
    def encode(self,x):
        z=0
        for v in reversed(x):
            z=z*self.p+(v%self.p)
        return z
    def add(self,x,y):
        if self.k==1:return (x+y)%self.p
        if self.p==2:return x^y
        return self.encode([a+b for a,b in zip(self.digits(x),self.digits(y))])
    @cache
    def mul(self,x,y):
        if self.k==1:return x*y%self.p
        a,b=self.digits(x),self.digits(y)
        t=[0]*(2*self.k-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                t[i+j]+=c*d
        for i in range(len(t)-1,self.k-1,-1):
            for j,c in enumerate(self.poly):
                t[i-self.k+j]+=t[i]*c
        return self.encode(t[:self.k])

def line(F):
    q=F.q
    order=q*q+q+1
    primes=factors(order)
    add,mul=F.add,F.mul
    def cubic_product(x,y,coeff):
        t=[0]*5
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                t[i+j]=add(t[i+j],mul(u,v))
        for i in (4,3):
            for j,c in enumerate(coeff):
                t[i-3+j]=add(t[i-3+j],mul(t[i],c))
        return tuple(t[:3])
    def power(n,coeff):
        x=(1,0,0)
        y=(0,1,0)
        while n:
            if n%2:x=cubic_product(x,y,coeff)
            y=cubic_product(y,y,coeff)
            n//=2
        return x
    for a in range(q):
        for b in range(1,q):
            for c in range(1,q):
                coeff=(c,b,a)
                t=power(order,coeff)
                if t[0]==0 or any(t[1:]):continue
                if any(not any(power(order//p,coeff)[1:]) for p in primes):continue
                ats=[mul(a,i) for i in range(q)]
                bts=[mul(b,i) for i in range(q)]
                cts=[mul(c,i) for i in range(q)]
                entries=[]
                x,y,z=1,0,0
                for j in range(order):
                    if z==0:entries.append(j)
                    x,y,z=cts[z],add(x,bts[z]),add(y,ats[z])
                assert (x,y,z)==t
                assert len(entries)==q+1
                assert len({(i-j)%order for i in entries for j in entries if i!=j})==order-1
                return coeff,entries
    raise ValueError(f"No cyclic line for field of order {q}")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("phases",type=Path)
    parser.add_argument("orders",help="comma-separated field orders")
    parser.add_argument("output",type=Path)
    opt=parser.parse_args()
    fields={r[0]:r for r in (list(map(int,l.split())) for l in opt.phases.read_text().splitlines())}
    lines={}
    for q in map(int,opt.orders.split(",")):
        _,p,k,h,*_=fields[q]
        coeff,marks=line(Field(p,k,h))
        lines[q]=dict(q=q,modulus=q*q+q+1,cubic=coeff,marks=marks)
        print(q,coeff,len(marks),flush=True)
    opt.output.write_text(json.dumps(lines,separators=(",",":"))+"\n")
