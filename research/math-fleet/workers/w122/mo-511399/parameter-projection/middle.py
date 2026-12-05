from math import isqrt
from functools import lru_cache
from sympy.solvers.diophantine.diophantine import diop_DN
from sympy import divisors
from exact import abc, marks
import json,sys

@lru_cache(maxsize=256)
def unit(D):
    a,b=diop_DN(D,1)[0]
    return int(a),int(b)

def pell(D,N,limit):
    """All y²-D z²=N with positive y,z and z<=limit, including conjugate orbits."""
    h=isqrt(D);result=set()
    if h*h==D:
        for d in divisors(abs(N)):
            for f in (d,-d):
                g=N//f
                if (g+f)%2 or (g-f)%(2*h):continue
                y,z=(g+f)//2,(g-f)//(2*h)
                if y>0 and 0<z<=limit:result.add((y,z))
        return result
    a,b=unit(D);assert a*a-D*b*b==1
    seeds=set()
    for r,s in diop_DN(D,N):
        r,s=int(r),int(s)
        for initial_y in (r,-r):
            for initial_z in (s,-s):
                y,z=initial_y,initial_z
                if y>=0 and z>=0:positive=(y>0 or z>0)
                elif y<=0 and z<=0:positive=False
                else:positive=(y*y>D*z*z) if y>0 else (D*z*z>y*y)
                if not positive:continue
                while y<0 or z<0:y,z=a*y+D*b*z,b*y+a*z
                while True:
                    yy,zz=a*y-D*b*z,a*z-b*y
                    if yy<0 or zz<0:break
                    y,z=yy,zz
                seeds.add((y,z))
    for y,z in seeds:
        while z<=limit:
            assert y*y-D*z*z==N
            if y and z:result.add((y,z))
            y,z=a*y+D*b*z,b*y+a*z
    return result

def run(X,K):
    counter=[0,0];squares=[0,0];extra=[[],[]];predicted=[0,0];brute=[0,0]
    for x in range(1,X+1):
        for f in (1,2):
            d=2*x+1 if f==1 else 4-5*x
            bound=K if f==1 else 2*K*K-3
            rows=pell(x,d,bound);counter[f-1]+=len(rows)
            small=set()
            for y,z in rows:
                if f==1:k=z
                else:
                    if y%2 or z%2==0:continue
                    k=isqrt((z+3)//2)
                    if 2*k*k-3!=z:continue
                if k<3 or k>K:continue
                if k<=150:small.add(k)
                _,b,c=abc(f,k);assert isqrt(1+b*x)**2==1+b*x
                squares[f-1]+=1
                p=(x+1)*(c*x+1);root=isqrt(p)
                if root*root==p:
                    if x in marks(f,k):predicted[f-1]+=1
                    else:extra[f-1].append([k,x,root*isqrt(1+b*x)])
            if x<=512:
                oracle={k for k in range(3,151) if (lambda q:isqrt(q)**2==q)(1+abc(f,k)[1]*x)}
                assert small==oracle,(f,x,small^oracle)
                brute[f-1]+=len(oracle)
    return dict(maximum_input=X,maximum_parameter=str(K),generalized_pell_solutions=counter,
       middle_square_cases=squares,recovered_known_marks=predicted,
       direct_oracle_recovered=brute,extra=extra)
if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]),10**int(sys.argv[2])),indent=2))
