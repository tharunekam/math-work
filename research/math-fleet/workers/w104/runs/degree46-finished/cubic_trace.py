"""Construct a common derivative value in two distinct trace slices of x^(2^j)N(x)."""
import csv,runpy,sys
from pathlib import Path
V=runpy.run_path(str(Path(__file__).resolve().parent.parent/'fixed-cores-finite/verify.py'))
m=23
q=1<<m
M=q*q-1
mod=V['check_mod'](m,33)
def mul(a,b):return V['mul'](a,b,mod)
def power(a,k):return V['power'](a,k,mod)
def tau(x,j):
    for _ in range(j):x=mul(x,x)
    return x
def tm(x,y):
    a,b=x%q,x//q;c,d=y%q,y//q
    return (mul(a,c)^mul(b,d))+q*(mul(a,d)^mul(b,c)^mul(b,d))
def tp(x,e):
    y=1
    while e:
        if e%2:y=tm(x,y)
        x=tm(x,x);e//=2
    return y
def D(x,e):return tp(x,e)^tp(x^1,e)
def solve(columns,rhs):
    basis={};kernel=[]
    for i,z in enumerate(columns):
        source=1<<i
        while z:
            pivot=z.bit_length()
            if pivot not in basis:
                basis[pivot]=z,source
                break
            v,carry=basis[pivot];z^=v;source^=carry
        if not z:kernel.append(source)
    sol=0
    while rhs:
        if rhs.bit_length() not in basis:return None,kernel
        z,carry=basis[rhs.bit_length()];rhs^=z;sol^=carry
    return sol,kernel
def witness(s,r,d):
    for shift in range(2*m):
        dreduced=(d<<shift)%M
        h=dreduced-q-1
        if h>0 and h<q and h&(h-1)==0:
            j=h.bit_length()-1
            break
    else:return
    for v in range(2,250):
        denom=tau(v,j)^v^1
        if not denom:continue
        u=power(denom,q-2)
        B=mul(u,v);C=B^u
        imag=mul(tau(B,j),B^1)
        assert B!=C and imag==mul(tau(C,j),C^1)
        def columns(b):
            return [mul(b^1,tau(1<<t,j))^mul(1<<t,1<<t)^mul(b,1<<t) for t in range(m)]
        col1,col2=columns(B),columns(C)
        off=mul(B,B)^B^mul(C,C)^C
        sol,_=solve(col1+col2,off)
        if sol is None:continue
        roots=[]
        for b,cols,a in [(B,col1,sol%q),(C,col2,sol//q)]:
            _,ker=solve(cols,0)
            span=[0]
            for w in ker:span += [n^w for n in span]
            roots.extend((a^z)+q*b for z in span)
        if len(roots)<6:continue
        output=D(roots[0],d)
        assert len(set(roots))==len(roots) and all(D(x,d)==output for x in roots)
        pairs=sorted({x&~1 for x in roots})
        assert len(pairs)>=3
        return s,r,d,6,output,*pairs[:3],v
    raise AssertionError((s,r,d,j))
if __name__=='__main__':
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['s','r','d','status','output','x0','x1','x2','trace_parameter'])
    for f in sys.argv[1:]:
        for line in open(f):
            s,r,d,*_=map(int,line.split())
            row=witness(s,r,d)
            if row:w.writerow(row)
