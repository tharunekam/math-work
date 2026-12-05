from fractions import Fraction as F
from math import comb,gcd,lcm
from functools import reduce
from sympy import Poly,Symbol,factor_list,factorint,primerange
from rank_bounds import local,symbol,insert
import json
import sys
t=Symbol('t');D=13
def seed(j):
    a,b=F(4),F(1)
    for _ in range(j):
        a,b=(11*a+39*b)/2,(3*a+11*b)/2
    return a,b
def polynomials(m,j):
    A,B=seed(j);scale=lcm(A.denominator,B.denominator)
    M=Poly(12*scale*(1-D*t*t)**m,t)
    re=sum(comb(2*m,2*i)*D**i*t**(2*i) for i in range(m+1))
    im=sum(comb(2*m,2*i+1)*D**i*t**(2*i+1) for i in range(m))
    N=Poly(int(scale*A)*re+int(scale*B)*D*im-4*scale*(1-D*t*t)**m,t)
    g=gcd(int(N.content()),int(M.content()))
    return N.exquo_ground(g),M.exquo_ground(g)
def run(m,j):
    N,M=polynomials(m,j)
    Fp=144*N**3+144*N*N*M+45*N*M*M+4*M**3
    # Factor pairwise differences by their displayed factors.
    diffs=[[Poly(16,t),M,2*N+M,3*N+M,6*N+M],
           [Fp,N-4*M],
           [Poly(9,t),N,16*N*N+16*N*M+5*M*M]]
    rootsets=[set()for _ in range(3)]
    for i,row in enumerate(diffs):
        for f in row:
            c,fs=f.factor_list();facs={int(p) for p in factorint(abs(int(c)))}|{h for h,k in fs}
            rootsets[i]|=facs;rootsets[(i+1)%3]|=facs
    S=[-1,*sorted(set.union(*rootsets),key=str)]
    n=len(S);basis={};rows=[]
    for k,w in enumerate(S[1:],1):
        if w not in rootsets[0]:insert(basis,1<<k)
        if w not in rootsets[1]:insert(basis,1<<(k+n))
        if w not in rootsets[2]:insert(basis,(1<<k)|(1<<(k+n)))
    values=sorted(set(F(i,k)for i in range(-12,13)for k in range(1,9)),key=lambda q:(max(abs(q.numerator),q.denominator),abs(q.numerator),q.denominator,q))
    primes=list(primerange(2,5000))
    for f in values:
        nn=F(N.eval(f));mm=F(M.eval(f))
        bn=nn/mm;cn=144*bn**3+144*bn**2+45*bn+4
        ew=[-4*bn,-4*cn,-bn*cn]
        if len(set(ew))<3:continue
        vals=[F(v)if isinstance(v,int)else F(v.eval(f))for v in S]
        if 0 in vals:continue
        sq=lcm(*(q.denominator for q in ew))**2
        e=[int(q*sq) for q in ew]
        vs=[q.numerator*q.denominator for q in vals]
        ps=[p for p in primes if p==2 or any(v%p==0 for v in vs)]
        for p in [0]+ps:
            if p:
                dims,im,count=local(e,p)
            else:
                idx=e.index(min(e));dims=1;im=[0,int(idx!=0)+2*int(idx!=1)];count=0
            cols=[symbol(v,p)for v in vs];cols+=[v<<dims for v in cols]
            old=len(basis)
            for a in range(1<<(2*dims)):
                if all((a&z).bit_count()%2==0 for z in im):insert(basis,sum(((v&a).bit_count()%2)<<k for k,v in enumerate(cols)))
            if old!=len(basis):rows.append([str(f),int(p),dims,im,len(basis)-old,count])
        if 2*n-len(basis)-2==4:break
    return dict(m=m,j=j,upper=2*n-len(basis)-2,used=len(rows),factors=[str(v.as_expr() if isinstance(v,Poly) else v) for v in S],rows=rows)
if __name__=='__main__':
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):
        for j in range(m):
            row=run(m,j);print(json.dumps(row,separators=(',',':')),flush=True)
