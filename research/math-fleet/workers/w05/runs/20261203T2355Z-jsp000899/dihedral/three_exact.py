"""Exact algebraic certificate for the low-distance generic-pair reduction.

Use a cyclotomic finite-field image to certify many cases cheaply. Exact
cyclotomic arithmetic eliminates nongeneric quadratic branches when needed.
The certificate is valid only if the report has zero unresolved cases.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import argparse
import json
from sympy import QQ, GF, isprime, primitive_root, sqrt_mod

def add(A,B):return (A[0]+B[0],A[1]+B[1])
def neg(A):return (-A[0],-A[1])
def sub(A,B):return (A[0]-B[0],A[1]-B[1])
def mulc(c,A):return (c*A[0],c*A[1])
def ev(A,t):return A[0]+A[1]*t

class Problem:
    def __init__(self,m,mod=None):
        self.m=m
        self.mod=mod
        if mod is None:
            self.K=QQ.cyclotomic_field(m)
            self.zeta=self.K.unit
        else:
            self.K=GF(mod)
            root=pow(int(primitive_root(mod)),(mod-1)//m,mod)
            self.zeta=self.K(root)
        one=self.K.one; zero=self.K.zero
        self.one=(one,zero);self.t=(zero,one)
        self.w=[self.zeta**i for i in range(m)]
        self.a=[one+one-self.w[j]-self.w[-j] for j in range(1,m//2+1)]
        # A cross match fixes z+zbar to 1+s-c (fixed outer c), or 1+s-c*s.
        self.constraints=[(one-a,one) for a in self.a]+[(one,one-a) for a in self.a]
    def data(self,case):
        typ,i,j,k=case
        if typ=='ab':
            s=(self.a[i]/self.a[j],self.K.zero)
            z=self.t
            total=ev(self.constraints[k],s[0])
            b=(total,-self.K.one)
        else:
            d=k
            s=self.t
            total=self.constraints[i]
            second=self.constraints[j]
            # z*w^d + zbar*w^-d equals the second prescribed affine form.
            z=mulc(self.K.one/(self.w[d]-self.w[-d]),
                sub(second,mulc(self.w[-d],total)))
            b=sub(total,z)
        poly=(z[0]*b[0]-s[0], z[0]*b[1]+z[1]*b[0]-s[1], z[1]*b[1])
        return s,z,b,poly
    def forms(self,data):
        s,z,b,p=data
        base=add(self.one,s)
        return ([mulc(a,self.one) for a in self.a]+[mulc(a,s) for a in self.a]
            +[sub(base,add(mulc(self.w[j],z),mulc(self.w[-j],b))) for j in range(self.m)])
    def modular_bound(self,data,H):
        s,z,b,(c,bt,a)=data
        forms=self.forms(data)
        if not a: # Degree could have dropped in reduction. Defer to characteristic zero.
            return False
        disc=(bt*bt-4*a*c)
        root=sqrt_mod(int(disc),self.mod)
        if root is None:
            # A root lies in the quadratic finite extension, where affine
            # values coincide precisely when both coefficients agree.
            return len(set(forms))>=H
        t1=(-bt+self.K(int(root)))/(2*a)
        t2=(-bt-self.K(int(root)))/(2*a)
        return all(len({ev(v,t) for v in forms})>=H for t in {t1,t2})
    def exact_residual(self,data,H):
        s,z,b,(c,bt,a)=data
        fs=self.forms(data)
        def check(t):
            zz=ev(z,t); bb=ev(b,t); ss=ev(s,t)
            # Negative/complex radii aren't used to exclude any case.
            if not ss or zz**self.m==bb**self.m: return True
            return len({ev(v,t) for v in fs})>=H
        if not a:
            if bt:return check(-c/bt),'linear'
            if c:return True,'empty'
            return False,'identically_zero'
        R=(-c/a,-bt/a)
        def mult(A,B):
            x=A[1]*B[1]
            return (A[0]*B[0]+x*R[0],A[0]*B[1]+A[1]*B[0]+x*R[1])
        def power(A,n):
            r=self.one
            while n:
                if n%2:r=mult(r,A)
                n//=2
                if n:A=mult(A,A)
            return r
        g=sub(power(z,self.m),power(b,self.m))
        if not g[1] and not g[0]:return True,'all_nongeneric'
        if g[1]:
            t=-g[0]/g[1]
            if not (a*t*t+bt*t+c):
                return check(-bt/a-t),'one_nongeneric'
        # If every root has sufficiently many different affine values,
        # repeated equalities can occur only at finitely many quotients in K.
        distinct=list(set(fs))
        if len(distinct)<H: return False,'generic_forms'
        # For a quadratic all additional collisions at a special t occur
        # only in the base field. It suffices to check those exact roots.
        found=set()
        for j,F in enumerate(distinct):
            for G in distinct[:j]:
                d=F[1]-G[1]
                if not d: continue
                x=G[0]-F[0]
                if not (a*x*x+bt*x*d+c*d*d):
                    t=x/d
                    if t not in found:
                        found.add(t)
                        if not check(t): return False,'genuine_sparse_or_nonphysical'
        return True,'exact_all_collisions'

def run(m):
    H=m+m//2
    # Keep p away from the order, denominators and small coincidences.
    p=(1_000_000//m+1)*m+1
    while not isprime(p): p+=m
    F=Problem(m,p)
    K=None
    stats=Counter()
    unresolved=[]
    h=m//2
    cases=( [('ab',i,j,k) for i in range(h) for j in range(i+1,h)
                for k in range(2*h)]
          + [('two',i,j,d) for i,j in product(range(2*h),repeat=2)
                for d in range(1,(m+1)//2)])
    for case in cases:
        data=F.data(case)
        if F.modular_bound(data,H):
            stats['modular_certified']+=1
            continue
        if K is None: K=Problem(m)
        out,status=K.exact_residual(K.data(case),H)
        stats[status]+=1
        if not out: unresolved.append(case)
    return {'m':m,'threshold':H,'prime':p,'cases':len(cases),
        'outcomes':dict(stats),'unresolved':unresolved}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('orders',type=int,nargs='+')
    args=p.parse_args()
    for m in args.orders:
        print(json.dumps(run(m)),flush=True)
