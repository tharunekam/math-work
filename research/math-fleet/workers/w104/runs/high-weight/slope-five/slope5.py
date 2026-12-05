"""Find actual six-input, non-real witnesses on the absolute line Tr_L/K(b)=1."""
import csv
import random
import sys


def binary_remainder(a,b):
    while a.bit_length()>=b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def binary_gcd(a,b):
    while b:
        a,b=b,binary_remainder(a,b)
    return a


class Field:
    def __init__(self,p):
        self.p=p
        self.q=1<<p
        factors=[]
        residue=p
        for factor in range(2,p+1):
            if residue%factor==0:
                factors.append(factor)
                while residue%factor==0:residue//=factor
        low=3
        while True:
            self.poly=self.q|low
            if self.poly.bit_count()%2:
                x=2
                bad=False
                for i in range(1,p+1):
                    x=self.sq(x)
                    if i in {p//v for v in factors} and binary_gcd(self.poly,x^2)!=1:
                        bad=True
                        break
                if not bad and x==2:break
            low+=2
    def mul(self,a,b):
        v=0
        while b:
            lo=b&-b
            v^=a<<(lo.bit_length()-1)
            b^=lo
        return binary_remainder(v,self.poly)
    def sq(self,a):
        v=0
        while a:
            lo=a&-a
            v^=1<<(2*(lo.bit_length()-1))
            a^=lo
        return binary_remainder(v,self.poly)
    def inv(self,a):
        assert a
        u,v=a,self.poly
        h,j=1,0
        while u!=1:
            k=u.bit_length()-v.bit_length()
            if k<0:
                u,v=v,u
                h,j=j,h
                k=-k
            u^=v<<k
            h^=j<<k
        return binary_remainder(h,self.poly)
    def trim(self,f):
        while f and not f[-1]:
            f.pop()
        return f
    def add(self,f,g):
        h=list(f)+[0]*max(0,len(g)-len(f))
        for i,c in enumerate(g):
            h[i]^=c
        return self.trim(h)
    def monic(self,f):
        if not f or f[-1]==1:return f
        e=self.inv(f[-1])
        return [self.mul(c,e) for c in f]
    def divmod(self,f,g):
        assert g and g[-1]==1
        f=list(f); n=len(g)-1; q=[0]*max(0,len(f)-n)
        for j in range(len(f)-1,n-1,-1):
            a=f[j]
            if a:
                for i in range(n):
                    if g[i]:f[j-n+i]^=self.mul(a,g[i])
                q[j-n]=a
        return self.trim(q),self.trim(f[:n])
    def gcd(self,f,g):
        while g:
            g=self.monic(g)
            f,g=g,self.divmod(f,g)[1]
        return self.monic(f)
    def sqmod(self,f,g):
        z=[0]*(2*len(f))
        for j,a in enumerate(f):z[j*2]=self.sq(a)
        return self.divmod(z,g)[1]
    def roots(self,f):
        f=self.monic(f)
        if len(f)<=1:return []
        if len(f)==2:return [f[0]]
        x=[0,1]; y=x
        for _ in range(self.p):y=self.sqmod(y,f)
        g=self.gcd(f,self.add(y,x))
        return self.split(g)
    def split(self,g):
        if len(g)<=1:return []
        if len(g)==2:return [g[0]]
        # Multipliers 1,t,...,t^(p-1) span K and their trace pairings separate roots.
        for i in range(self.p):
            u=[0,1<<i]; tr=[]
            for _ in range(self.p):
                tr=self.add(tr,u);u=self.sqmod(u,g)
            a=self.gcd(g,tr)
            if 1<len(a)<len(g):
                return self.split(a)+self.split(self.divmod(g,a)[0])
        raise ArithmeticError("linear factor split failed")
    def halftrace(self,x):
        y=0; u=x
        for _ in range((self.p+1)//2):
            y^=u;u=self.sq(self.sq(u))
        return y if self.sq(y)^y==x else None
    def extmul(self,x,y):
        a,b=x%self.q,x//self.q
        c,d=y%self.q,y//self.q
        ac=self.mul(a,c);bd=self.mul(b,d)
        return ac^bd^((self.mul(a^b,c^d)^ac)<<self.p)
    def extpow(self,x,n):
        y=1
        while n:
            if n&1:y=self.extmul(y,x)
            x=self.extmul(x,x);n>>=1
        return y


def candidates(K,r):
    nu=K.sq(r)^r^1; n2=K.sq(nu);n3=K.mul(nu,n2)
    R=[0]*15
    for j,v in ((14,n3),(13,n3),(11,n2),(10,n2),(7,n2),(6,n3^nu),(5,n3^n2),(4,n2),(3,n2^nu^1),(2,nu^1),(1,nu),(0,1)):
        R[j]=v
    out=[]
    for t in K.roots(R):
        if t in (0,1):continue
        t2=K.sq(t); h=t^t2; h2=K.sq(h);h3=K.mul(h,h2)
        real=[K.mul(r,h3)^h2^t2,K.mul(r^1,h2)^t2,h^1,r]
        imag=[h3^h2^K.mul(t2,h),K.mul(r,h2),K.mul(r^1,h),1]
        for z in K.roots(K.gcd(real,imag)):
            a=K.halftrace(z^t2)
            if a is None:continue
            x=((t<<K.p)|a)&~1
            assert K.extpow(x,2*K.q-3)^K.extpow(x^1,2*K.q-3)==(K.q^r)
            out.append(x)
    return sorted(set(out))


def search(p,max_tries=150):
    K=Field(p); rng=random.Random(401119+p)
    for i in range(max_tries):
        r=rng.randrange(K.q)
        ws=candidates(K,r)
        if len(ws)>=3:
            return [p,K.poly,r,K.q^r,*ws[:3],i+1,len(ws)]
    raise RuntimeError(f"no six witnesses p={p}, tries={max_tries}")


if __name__=='__main__':
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['p','polynomial','r','output','x0','x1','x2','trials','pairs_recovered'])
    for p in map(int,sys.argv[1:]):
        w.writerow(search(p));sys.stdout.flush()
