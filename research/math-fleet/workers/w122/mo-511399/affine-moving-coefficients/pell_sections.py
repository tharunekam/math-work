"""Search for extra regular sections over the new quadratic Pell base."""
from itertools import product
import json
import sys
from sympy import QQ
from sympy.polys.fields import field

K,z=field('z',QQ)
g=z*z-10
t=-1-(2*z+6)/g
s=1+z*(t+1)
assert s*s==10*t*t+14*t+5
b=18*t+11;c=1+(t+1)*b
A=b*c; B=b+c+A; C=1+b+c
f=lambda x:(1+x)*(1+b*x)*(1+c*x)
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;u,v=q
    if x==u and y==-v:return None
    m=(3*A*x*x+2*B*x+C)/(2*y) if x==u else (v-y)/(u-x)
    w=(m*m-B)/A-x-u
    return w,-y+m*(x-w)
def multiples(P,n):
    out={0:None}
    for k in range(1,n+1):
        out[k]=add(out[k-1],P);out[-k]=(out[k][0],-out[k][1])
    return out
def conjugate(sign):
    x=14*t+9+sign*4*s
    y=((-198*t*t-283*t-101)*x+324*t**3+504*t*t+205*t+9)/2
    return x,y
r=9*t+4
seeds=[(K.zero,K.one),(r,(1+r)*(1+2*r)*(1+r/3)),conjugate(1)]
assert all(y*y==f(x) for x,y in seeds+[conjugate(-1)])
torsion=[None]+[(u,K.zero) for u in (-K.one,-1/b,-1/c)]
names={x:n for x,n in [(K(-1),'-1'),(K.zero,'0'),(t,'t'),(r,'9t+4'),
                         (conjugate(1)[0],'14t+9+4s'),(conjugate(-1)[0],'14t+9-4s')]}
def regular(x):
    if not x:return True
    if x.numer.degree()>x.denom.degree():return False
    f=x.denom;d=g.numer
    while f.degree()>=2:
        f,rem=divmod(f,d)
        if rem:return False
    return f.degree()==0
if __name__=='__main__':
    R=int(sys.argv[1]);bound=int(sys.argv[2]);muls=[multiples(P,R) for P in seeds]
    count=0;out={}
    for i,j,k in product(range(0,R+1),range(-R,R+1),range(-R,R+1)):
        if (i,j,k)<(0,0,0) or abs(i)+abs(j)+abs(k)>bound:continue
        Q=add(add(muls[0][i],muls[1][j]),muls[2][k])
        for u,T in enumerate(torsion):
            R0=add(Q,T)
            count+=1
            if R0 is not None and regular(R0[0]):
                key=names.get(R0[0],str(R0[0]))
                assert R0[1]*R0[1]==f(R0[0])
                out.setdefault(key,[]).append([i,j,k,u])
    print(json.dumps({'basis_coefficient_bound':R,'sum_abs_bound':bound,'cases':count,'regular':out},indent=2))
