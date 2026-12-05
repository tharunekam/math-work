"""Search generalized Pell representatives by locating the reduced principal cycle."""
from itertools import product
from math import prod,isqrt
from flint import fmpz
from sympy import sqrt_mod
from pell_fibers import records,combine
from stream_unit import multiply
I=tuple(map(fmpz,(1,0,0,1)))

class PrincipalCycle:
    def __init__(self,D,block=384):
        self.D=D;self.h=h=isqrt(D);assert h*h<D;self.block=block
        P,Q=h,1;self.starts={};blocks=[];steps=0
        while True:
            self.starts[P,Q]=len(blocks)
            a,b,c,d=1,0,0,1
            for _ in range(block):
                t=(P+h)//Q;a,b,c,d=a*t+b,a,c*t+d,c
                P=t*Q-P;Q=(D-P*P)//Q;steps+=1
                if (P,Q)==(h,1):break
            blocks.append(tuple(map(fmpz,(a,b,c,d))))
            if (P,Q)==(h,1):break
        self.period=steps;self.size=len(blocks);size=1
        while size<len(blocks):size*=2
        self.offset=size;self.tree=[I]*(2*size)
        for i,m in enumerate(blocks):self.tree[size+i]=m
        for i in range(size-1,0,-1):self.tree[i]=multiply(self.tree[2*i],self.tree[2*i+1])
        self.full=self.tree[1]
    def tail(self,l):
        r=self.offset+self.size;l+=self.offset;front=back=I
        while l<r:
            if l%2:front=multiply(front,self.tree[l]);l+=1
            if r%2:r-=1;back=multiply(self.tree[r],back)
            l//=2;r//=2
        return multiply(front,back)
    def reduced(self,P,Q):
        return Q>0 and P<=self.h and P+Q>self.h and P+self.h>=Q
    def stream(self,M,z,k,limit):
        D,h=self.D,self.h;g=k//isqrt(M);vmax=((fmpz(limit)**2-k*k)//D).isqrt()//g
        if vmax<1:return
        P,Q=-z,M;sgn=1;A,B,C,H=I;attained=False
        def get():
            if Q!=sgn:return None
            u=M*A+z*C
            if u>0 and C>0 and g*u<=limit:
                assert u*u-D*C*C==M
                return int(g*u),int(g*C)
            return None
        walked=0
        while True:
            reduced=self.reduced(P,Q)
            if reduced and (P,Q) in self.starts:break
            if reduced:
                if walked>=self.block:return
                walked+=1
            t=(P+h+(Q<0))//Q
            A,B,C,H=A*t+B,A,C*t+H,C
            if C>vmax:return
            P=t*Q-P;assert (D-P*P)%Q==0;Q=(D-P*P)//Q;sgn=-sgn
            hit=get()
            if hit:yield hit
        start=self.starts[P,Q]
        jump=self.tail(start) if start else self.full;length=self.period-start*self.block
        P,Q=h,1
        while True:
            A,B,C,H=multiply((A,B,C,H),jump)
            if C>vmax:return
            if length%2:sgn=-sgn
            hit=get()
            if hit:yield hit
            length=self.period;jump=self.full

def indexed_records(D,k,factors,limit,cycle=None):
    if limit<=k:return
    if isqrt(D)**2==D:
        yield from records(D,k,factors,limit);return
    pc=cycle or PrincipalCycle(D);tables=[]
    for p,e in factors.items():
        t=[(1,(0,))]
        for j in range(1,e+1):
            m=p**(2*j);roots=tuple(map(int,sqrt_mod(D,m,all_roots=True)))
            if roots:t.append((m,roots))
        tables.append(t)
    for terms in product(*tables):
        starts=[0];M=1
        for mod,rs in terms:
            starts=[combine(r,M,s,mod) for r in starts for s in rs];M*=mod
        for z in starts:
            assert (z*z-D)%M==0
            yield from pc.stream(M,z,k,limit)

if __name__=='__main__':
    from sympy import factorint
    n=0
    for D in range(1,76):
        for k in range(1,25):
            args=(D,k,factorint(k),10**32)
            cycle=PrincipalCycle(D,block=5) if isqrt(D)**2!=D else None
            assert sorted(indexed_records(*args,cycle=cycle))==sorted(records(*args)),(D,k)
            n+=1
    print('Verified',n,'complete searches against direct convergent norms',flush=True)
