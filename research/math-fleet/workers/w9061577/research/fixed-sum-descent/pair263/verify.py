"""Replay transformations, local obstructions and all four ±263 unit equations."""
from pathlib import Path
from fractions import Fraction
import json
import math

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
table=json.loads((folder/'certificate.json').read_text())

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


def normalized_charts(p,m):
    yield from ((s,1) for s in range(m))
    yield from ((1,t) for t in range(0,m,p))

def square_chart(f,g,p,m):
    squares={pow(x,2,m) for x in range(m)}
    for s,t in normalized_charts(p,m):
        u,v=evaluate(f,s,t)%m,evaluate(g,s,t)%m
        if u in squares and (v-1578*u)%math.gcd(m,3156*u)==0:
            return True
    return False

def fixed_rhs(f,g,h,p,m):
    # Scale of a normalized projective pair at this prime is a p-adic unit.
    # Before normalization F=h and G/F is 1578 times an odd integer.
    fourth={pow(x,4,m) for x in range(m) if x%p}
    for s,t in normalized_charts(p,m):
        a,b=evaluate(f,s,t),evaluate(g,s,t)
        if (b-1578*a)%math.gcd(3156*h,m): continue
        if any((u*a-h)%m==0 for u in fourth): return True
    return False


def roots(f,p):
    return [s for s in range(p) if evaluate(f,s,1)%p==0], f[4]%p==0

def verify_fiber(j):
    data=table[str(j)]
    raw=json.loads((worker/'verification/midpoint-extension'/str(j)/'maps.json').read_text())
    models={}
    assert [r[0] for r in raw]==([1,2,3] if j<0 else [1])
    for (i,f0,g0,b0),row in zip(raw,data['models'],strict=True):
        assert row['id']==i and row['B']=='1'
        f,g=[list(map(int,row[key])) for key in ('F','G')]
        m=list(map(int,row['M'])); q=int(row['square'])
        assert m[0]*m[3]!=m[1]*m[2] and q>0 and math.isqrt(q)**2==q
        assert coefficients(f0,m)==[q*v for v in f]
        assert coefficients(g0,m)==[b0*q*v for v in g]
        models[i]=f,g
    chars=[]
    for row in data['chars']:
        p,z=row['p'],row['z']
        a=-(6*j)**2; b=(6*j)**3*(210768-2*j**3+2*j)
        assert prime(p) and (z**3+a*z+b)%p==0 and (3*z*z+a)%p
        vals=[(g[4]-z*f[4])%p for f,g in models.values()]
        bits=[int(pow(v,(p-1)//2,p)==p-1) for v in vals]
        assert 0 not in vals and vals==row['vals'] and bits==row['c']
        chars.append(bits)
    assert len(set(zip(*chars))|{(0,)*len(chars)})==len(models)+1
    if j<0:
        assert not square_chart(*models[1],2,4)
        f,g=models[2]
        assert all(v%263==0 for v in f) and all(v%263**2==0 for v in g)
        rf,inf=roots([v//263 for v in f],263)
        rg,ing=roots([v//263**2 for v in g],263)
        assert (rf,inf)==([144,177],False) and (rg,ing)==([67,120],False)
    f,g=models[max(models)]
    p=263; expected=(171,247) if j<0 else (205,113)
    off,u=expected
    assert roots(f,p)==([off],False)
    transformed=coefficients(f,[p,off,0,1])
    assert all(c%(p*p)==0 for c in transformed)
    assert [(c//(p*p))%p for c in transformed]==[u,0,0,0,0]
    assert pow(u,(p-1)//2,p)==p-1
    bound=math.lcm(bezout(f,g),bezout(f[::-1],g[::-1]))
    factors=[(int(p),e) for p,e in data['factors']]
    assert int(data['bound'])==bound==math.prod(p**e for p,e in factors)
    assert all(prime(p) for p,e in factors)
    rhs=[1]
    for p,e in factors:
        rhs=[h*p**(2*k) for h in rhs for k in range(e//2+1)]
    rhs=[h for h in rhs if h%263]
    for p,m in [(2,256),(3,27),(5,25)]:
        rhs=[h for h in rhs if fixed_rhs(f,g,h,p,m)]
    assert sorted(rhs)==([1,36] if j<0 else [4,9])
    for h in rhs:
        forms=data['unitCases'][str(h)]; assert len(forms)==1
        row=forms[0]; cur=f; target=h
        for rev,h0,p0,d0 in row['ops']:
            p,off,div=map(int,(p0,h0,d0))
            assert target%p==0 and roots(cur,p)==(([],True) if rev else ([off],False))
            if rev: assert off==0
            cur=coefficients(cur,[0,1,p,0] if rev else [p,off,0,1])
            assert all(c%div==0 for c in cur) and target%div==0
            cur=[c//div for c in cur]; target//=div
        assert target==1 and cur==list(map(int,row['F']))
        m=list(map(int,row['change']))
        assert abs(m[0]*m[3]-m[1]*m[2])==1
        assert coefficients(cur,m)==list(map(int,row['reduced']))
    print(f'{j:+d}: all {len(models)} projective covers checked, residual RHS {sorted(rhs)}; both unit changes exact')

for j in [-263,263]:
    verify_fiber(j)
