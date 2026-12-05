from math import isqrt
from pathlib import Path
import sys,json
def abc(f,k):
    z=k*k
    if f==1:return (1,z+2,(z+1)*(z**3+3*z*z+2*z-1))
    return (1,z*z-3*z+1,z**3-7*z*z+13*z-3)
def marks(f,k):
    z=k*k
    if f==1:return {z+1,k*(k-1)*(z-k+2),k*(k+1)*(z+k+2),z**3+2*z*z+z-2}
    return {z-5,z-1,z*z-2*k**3-3*z+6*k-1,z*z+2*k**3-3*z-6*k-1}
def run(f,K,X,path):
    expected={(k,x) for k in range(3,isqrt(X+10)+5) if k<=K for x in marks(f,k) if 1<=x<=X}
    found=set();extra=[];n=0
    for line in open(path):
        k,x=map(int,line.split());a,b,c=abc(f,k);n+=1
        v=(a*x+1)*(b*x+1)*(c*x+1);y=isqrt(v)
        if y*y!=v:continue
        if (k,x) in expected:found.add((k,x))
        else:extra.append([k,x,y])
    assert found==expected, sorted(expected-found)[:5]
    return dict(family=f,k=[3,K],x=[1,X],pairs=(K-2)*X,modular_survivors=n,known=len(found),extra=extra)
if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]),indent=2))
