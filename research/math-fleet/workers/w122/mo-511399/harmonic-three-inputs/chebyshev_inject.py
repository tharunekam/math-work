from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod
import subprocess
from sympy import factor_list, Poly, Symbol, primerange
import json
t=Symbol('t')
N=13*t-4
M=6*(1-13*t*t)
numer=144*N**3+144*N*N*M+45*N*M*M+4*M**3
roots=[-4*N*M**3,-4*numer*M,-N*numer]
pairs=[]
for i,j in [(0,1),(1,2),(2,0)]:
    const,fs=factor_list(roots[i]-roots[j]);pairs.append([Poly(f,t) for f,m in fs])
prime=list(primerange(3,2200))
def independent(values):
    basis={}
    for p in prime:
        if any(gcd(v,p)>1 for v in values):continue
        vec=sum((pow(v%p,(p-1)//2,p)==p-1)<<i for i,v in enumerate(values))
        while vec:
            k=vec.bit_length()-1
            if k in basis:vec^=basis[k]
            else:basis[k]=vec;break
        if len(basis)==len(values):return True
    return False
vals=sorted(set(F(i,j) for i in range(-20,21) for j in range(1,13) if i),key=lambda f:(max(abs(f.numerator),f.denominator),abs(f.numerator),f.denominator))
for f in vals:
    ew=[F(int(Poly(g,t).eval(f).p),int(Poly(g,t).eval(f).q)) for g in roots]
    if len(set(ew))<3:continue
    # Finite integer content of all root differences has support contained in 2,3,13.
    testsets=[]
    for i in range(3):
        a=sorted(set(pairs[i]+pairs[(i+1)%3]),key=str)
        dv=[F(v.eval(f)) for v in a]
        values=[-1,2,3,13]+[v.numerator*v.denominator for v in dv]
        if not independent(values):break
        testsets.append([str(x.as_expr()) for x in a])
    if len(testsets)!=3:continue
    a2=-sum(ew);a4=sum(x*y for x,y in combinations(ew,2));a6=-prod(ew)
    scr=f'E=ellinit([0,{a2},0,{a4},{a6}]);r=ellrank(E);print(r[1]," ",r[2]," ",r[3]," ",elltors(E)[1]);\n'
    try:
        s=subprocess.run(['pari-local/gp-2.17','-fq','-s','60000000'],input=scr,text=True,capture_output=True,timeout=12)
        print(json.dumps(dict(t=str(f),r=s.stdout.strip(),err=s.stderr[:150],roots=list(map(str,ew)))),flush=True)
        if len(s.stdout.strip().split())==4 and int(s.stdout.strip().split()[1])==4:break
    except subprocess.TimeoutExpired:print(json.dumps(dict(t=str(f),timeout=True)),flush=True)
