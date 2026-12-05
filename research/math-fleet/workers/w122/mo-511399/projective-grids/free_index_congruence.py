"""Decide integrality of the nonconstant regular section along every Pell power."""
import json
from math import gcd,lcm
from sympy import factorint
from free_index_specialization import pell
def local(n,modulus,target):
    d=n*n-1;u,v=0,1;answers=[];k=0
    while True:
        if (u*u-target)%modulus==0:answers.append(k)
        u,v=(n*u+v)%modulus,(d*u+n*v)%modulus;k+=1
        if (u,v)==(0,1):return k,answers
def solve(n,i,j):
    A,_=pell(n,i);B,_=pell(n,j);a,b=A*A,B*B;period=1;classes=[0];local_tests=[]
    for p,e in factorint(a*b).items():
        M=int(p**e);r,vs=local(n,M,a+b)
        local_tests.append([M,r,len(vs)])
        g=gcd(r,period);joined=set();sub=r//g
        inv=pow(period//g,-1,sub)
        for z in classes:
            for v in vs:
                if (v-z)%g==0:joined.add(z+period*(((v-z)//g*inv)%sub))
        classes=sorted(joined);period=lcm(period,r)
        if not classes:break
    first=min((v if v>j else v+((j-v)//period+1)*period for v in classes),default=None)
    if first is not None:
        # Fast binary powering in the Pell ring, directly modulo ab.
        mod=a*b;d=n*n-1
        x,y=1,0;v,w=n,1;k=first
        while k:
            if k%2:x,y=(x*v+d*y*w)%mod,(x*w+y*v)%mod
            v,w=(v*v+d*w*w)%mod,2*v*w%mod;k//=2
        assert (y*y-a-b)%mod==0
    return dict(n=n,i=i,j=j,ab=[a,b],local=local_tests,period=period,residues=classes,residue_count=len(classes),first_index=first)
if __name__=='__main__':
    for n in range(2,6):
        for i,j in [(1,3),(1,4),(2,3),(2,4),(3,4)]:
            print(json.dumps(solve(n,i,j),separators=(',',':')),flush=True)
