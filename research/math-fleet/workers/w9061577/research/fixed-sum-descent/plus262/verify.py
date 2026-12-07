"""Independently replay the +262 signed midpoint reduction and all four unit equations."""
from pathlib import Path
from fractions import Fraction
import json
import math

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
data=json.loads((folder/'certificate.json').read_text())
raw=json.loads((worker/'verification/midpoint-extension/262/maps.json').read_text())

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
        if u in squares and (v-1572*u)%math.gcd(m,3144*u)==0:
            return True
    return False

def fixed_rhs(f,g,h,p,m):
    # Scale of a normalized projective pair at this prime is a p-adic unit.
    # Before normalization F=h and G/F is a 1572 times an odd integer.
    fourth={pow(x,4,m) for x in range(m) if x%p}
    for s,t in normalized_charts(p,m):
        a,b=evaluate(f,s,t),evaluate(g,s,t)
        if (b-1572*a)%math.gcd(3144*h,m): continue
        if any((u*a-h)%m==0 for u in fourth): return True
    return False

models={}
assert [r[0] for r in raw]==[1,2,3]
for (i,f0,g0,b0),row in zip(raw,data['models'],strict=True):
    assert row['id']==i and row['B']=='1'
    f,g=[list(map(int,row[k])) for k in ('F','G')]
    m=list(map(int,row['M']))
    q=int(row['square'])
    assert m[0]*m[3]!=m[1]*m[2] and q>0 and math.isqrt(q)**2==q
    assert coefficients(f0,m)==[q*v for v in f]
    assert coefficients(g0,m)==[b0*q*v for v in g]
    models[i]=f,g

assert not square_chart(*models[2],3,27)
assert not square_chart(*models[3],2,32)
pairs=[]
for row in data['characters']:
    p,z=row['p'],row['z']
    a=-(6*262)**2; b=(6*262)**3*(210768-2*262**3+2*262)
    assert prime(p) and (z**3+a*z+b)%p==0 and (3*z*z+a)%p!=0
    vals=[(g[4]-z*f[4])%p for f,g in models.values()]
    bits=[int(pow(v,(p-1)//2,p)==p-1) for v in vals]
    assert 0 not in vals and vals==row['vals'] and bits==row['c']
    pairs.append(bits)
assert len(set(zip(*pairs))|{(0,0)})==4

f,g=models[1]
bound=math.lcm(bezout(f,g),bezout(f[::-1],g[::-1]))
factors=[(int(p),e) for p,e in data['factors']]
assert int(data['class1Bound'])==bound==math.prod(p**e for p,e in factors)
assert all(prime(p) for p,e in factors)
rhs=[1]
for p,e in factors:
    rhs=[h*p**(2*k) for h in rhs for k in range(e//2+1)]
assert len(rhs)==27
for p,m in [(2,16),(3,27)]:
    rhs=[h for h in rhs if fixed_rhs(f,g,h,p,m)]
assert sorted(rhs)==[1,9,17161,154449,294499921,2650499289]
assert [s for s in range(131) if evaluate(f,s,1)%131==0]==[18] and f[4]%131
m=[131,18,0,1]; values=coefficients(f,m)
assert all(v%17161==0 for v in values)
assert [(v//17161)%131 for v in values]==[107,0,0,0,0]
rhs=[h for h in rhs if h%(131**4)]
assert sorted(rhs)==[1,9,17161,154449]
for h in rhs:
    forms=data['unitCases'][str(h)]; assert len(forms)==1
    row=forms[0]; cur=f; target=h
    for rv,h0,p0,div0 in row['ops']:
        p,off,div=map(int,(p0,h0,div0))
        assert target%p==0
        finite=[s for s in range(p) if evaluate(cur,s,1)%p==0]
        infinity=cur[4]%p==0
        assert (finite,infinity)==(([],True) if rv else ([off],False))
        if rv: assert off==0
        cur=coefficients(cur,[0,1,p,0] if rv else [p,off,0,1])
        assert all(y%div==0 for y in cur) and target%div==0
        cur=[y//div for y in cur]; target//=div
    assert cur==list(map(int,row['F'])) and target==1
    matrix=list(map(int,row['change']))
    assert abs(matrix[0]*matrix[3]-matrix[1]*matrix[2])==1
    assert coefficients(cur,matrix)==list(map(int,row['reduced']))
print('All 3 PGL_2 and covariant identities and 3 nonneutral characters verified.')
print('Classes 2,3 excluded mod 27,32; complete class 1 RHS and 4 unit equations verified.')
