"""Verify all reductions from the archived native -258 two-cover maps to three unit forms."""
import json, math
from fractions import Fraction
from pathlib import Path

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
raw=json.loads((worker/"verification/midpoint-extension/-258/maps.json").read_text())
record=json.loads((folder/"candidate-units.json").read_text())
prior=json.loads((worker/"verification/midpoint-extension/-258/local.json").read_text())
assert prior["survivors"]==record["remainingClasses"]==[1,3,5,7]

def evaluate(p,s,t):
    return sum(c*s**i*t**(4-i) for i,c in enumerate(p))

def coefficients(p,M):
    a,b,c,d=M
    ans=[0]*5
    for i,fi in enumerate(p):
        for k in range(i+1):
            for l in range(5-i):
                ans[k+l]+=fi*math.comb(i,k)*a**k*b**(i-k)*math.comb(4-i,l)*c**l*d**(4-i-l)
    return ans

def bezout(f,g):
    # Solve u*f+v*g=1 in Q[X], deg(u),deg(v)<4.
    mat=[[Fraction(([f,g][j//4][k-j%4] if 0<=k-j%4<5 else 0))
          for j in range(8)]+[Fraction(k==0)] for k in range(8)]
    for i in range(8):
        h=next(j for j in range(i,8) if mat[j][i])
        mat[i],mat[h]=mat[h],mat[i]
        x=mat[i][i]; mat[i]=[v/x for v in mat[i]]
        for j in range(8):
            if j==i: continue
            x=mat[j][i]; mat[j]=[a-x*b for a,b in zip(mat[j],mat[i])]
    return math.lcm(*(r[-1].denominator for r in mat))

def prime(p):
    return p>=2 and all(p%k for k in range(2,math.isqrt(p)+1))

def possible(f,g,h,p,k):
    m=p**k
    cond=math.gcd(3096*h,m)
    fourth={pow(x,4,m) for x in range(m) if x%p}
    for s,t in [(s,1) for s in range(m)]+[(1,t) for t in range(0,m,p)]:
        a=evaluate(f,s,t)%m; b=evaluate(g,s,t)%m
        if (b-1548*a)%cond: continue
        d=math.gcd(a,m)
        if h%d: continue
        n=m//d
        if n==1: return True
        unit=(h//d)*pow(a//d,-1,n)%n
        if any(x%n==unit for x in fourth): return True
    return False

def primitive_roots(f,p):
    return [i for i in range(p) if evaluate(f,i,1)%p==0], f[-1]%p==0

def matmul(A,B):
    a,b,c,d=A
    r,s,v,w=B
    return [a*r+b*v,a*s+b*w,c*r+d*v,c*s+d*w]

reduced={}
survive={}
for old,row in zip(raw,record["reduced"],strict=True):
    i,f0,g0,b0=old
    assert i==row['i']
    f,g=[list(map(int,row[k])) for k in ['F','G']]
    a,b,c,d=M=tuple(map(int,row['M'])); scale=int(row['square'])
    assert row['B']=='1' and a*d!=b*c and scale>0 and math.isqrt(scale)**2==scale
    assert coefficients(f0,M)==[scale*y for y in f]
    assert coefficients(g0,M)==[scale*b0*y for y in g]
    reduced[i]=f,g
    if i not in prior['survivors']: continue
    bound=math.lcm(bezout(f,g),bezout(f[::-1],g[::-1]))
    assert bound==int(row['bound'])
    factors=[(int(p),e) for p,e in row['factors']]
    assert all(prime(p) for p,e in factors)
    assert math.prod(p**e for p,e in factors)==bound
    hs=[1]
    for p,e in factors:
        hs=[h*p**(2*k) for h in hs for k in range(1+e//2)]
    for p,k in [(2,4),(3,1),(5,1),(43,2)]:
        hs=[h for h in hs if possible(f,g,h,p,k)]
    z=next(z for z in record['at43'] if z['i']==i)
    root=int(z['h'])
    assert primitive_roots(f,43)==([root],False)
    normalized=list(map(int,z['coeff']))
    assert coefficients(f,[43,root,0,1])==[43**2*y for y in normalized]
    assert normalized[0]%43 and all(c%43==0 for c in normalized[1:])
    hs=sorted(h for h in hs if h%43**4)
    survive[i]=hs
assert survive=={1:[1],3:[7396],5:[7396],7:[]}

for u in record['unitCases']:
    i=u['i']; f,g=reduced[i]; h=u['h']; cur=f; M=[1,0,0,1]; H=h
    for rv,offset,primeText,contentText in u['ops']:
        p,off,div=int(primeText),int(offset),int(contentText)
        common=math.gcd(H,math.gcd(*cur))
        H//=common; cur=[x//common for x in cur]
        assert H%p==0 and not rv
        assert primitive_roots(cur,p)==([off],False)
        m=[p,off,0,1]; cur=coefficients(cur,m); M=matmul(M,m)
        assert H%div==0 and all(y%div==0 for y in cur)
        H//=div; cur=[y//div for y in cur]
    assert H==1 and cur==list(map(int,u['F'])) and M==list(map(int,u['M']))
    U=list(map(int,u['U']))
    assert abs(U[0]*U[3]-U[1]*U[2])==1
    T=matmul(M,U)
    assert T==list(map(int,u['totalMatrix']))
    assert coefficients(f,T)==[h*x for x in map(int,u['Fin'])]
    assert u['zDen']=='1' and coefficients(g,T)==[1548*h*x for x in map(int,u['zNum'])]
print("7 exact projective model changes; 4 prior survivor classes checked")
print("Class 7: excluded. Classes 1,3,5: precisely one necessary unit Thue equation each.")
print("All transformations and integer z recovery verified.")
