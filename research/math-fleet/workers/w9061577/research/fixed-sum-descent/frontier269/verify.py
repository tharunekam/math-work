"""Exact verification of every quartic reduction for -267 and both signs of 269."""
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

def square_chart(f,g,p,m,j):
    T=6*abs(j)
    squares={pow(x,2,m) for x in range(m)}
    for s,t in normalized_charts(p,m):
        u,v=evaluate(f,s,t)%m,evaluate(g,s,t)%m
        if u in squares and (v-T*u)%math.gcd(m,2*T*u)==0:
            return True
    return False

def fixed_rhs(f,g,h,p,m,j):
    T=6*abs(j)
    # Scale of a normalized projective pair at this prime is a p-adic unit.
    # Before normalization F=h and G/F is 6j times an odd integer.
    fourth={pow(x,4,m) for x in range(m) if x%p}
    for s,t in normalized_charts(p,m):
        a,b=evaluate(f,s,t),evaluate(g,s,t)
        if (b-T*a)%math.gcd(2*T*h,m): continue
        if any((u*a-h)%m==0 for u in fourth): return True
    return False


def roots(f,p):
    return [s for s in range(p) if evaluate(f,s,1)%p==0], f[4]%p==0


def verify_fiber(j):
    row=table[str(j)]
    raw=json.loads((worker/'verification/midpoint-extension'/str(j)/'maps.json').read_text())
    assert [z[0] for z in raw]==list(range(1,4 if j==-267 else 8))
    models={}
    for (i,f0,g0,b0),z in zip(raw,row['models'],strict=True):
        assert z['id']==i and z['B']=='1'
        f,g=[list(map(int,z[k])) for k in ('F','G')]
        m=list(map(int,z['M'])); q=int(z['square'])
        assert m[0]*m[3]!=m[1]*m[2] and q>0 and math.isqrt(q)**2==q
        assert coefficients(f0,m)==[q*a for a in f]
        assert coefficients(g0,m)==[q*b0*a for a in g]
        models[i]=f,g
    chars=[]
    for z in row['characters']:
        p,t=z['p'],z['z']; A=-(6*j)**2; B=(6*j)**3*(210768-2*j**3+2*j)
        assert prime(p) and (t**3+A*t+B)%p==0 and (3*t*t+A)%p
        vals=[(g[4]-t*f[4])%p for f,g in models.values()]
        bits=[int(pow(v,(p-1)//2,p)==p-1) for v in vals]
        assert 0 not in vals and vals==z['vals'] and bits==z['c']
        chars.append(bits)
    assert len(set(zip(*chars))|{(0,)*len(chars)})==len(models)+1

    p=89 if j==-267 else 269
    for z in row['models']:
        i=z['id']; f,g=models[i]
        if z['excludedModuli']:
            m=int(z['excludedModuli'][0])
            q=next(q for q in (2,3,p) if m%q==0)
            assert not square_chart(f,g,q,m,j)
            continue
        if j==-269 and i in (1,5):
            assert all(v%p==0 for v in f) and all(v%(p*p)==0 for v in g)
            assert roots([v//(p*p) for v in g],p)==([],False)
            continue
        data=row['cases'][str(i)]
        bound=math.lcm(bezout(f,g),bezout(f[::-1],g[::-1]))
        factors=[(int(q),e) for q,e in data['factors']]
        assert int(data['bound'])==bound==math.prod(q**e for q,e in factors)
        assert all(prime(q) for q,e in factors)
        rhs=[1]
        for q,e in factors:
            rhs=[h*q**(2*k) for h in rhs for k in range(e//2+1)]
        for q,m in [(2,256),(3,27),(5,25),(p,p)]:
            rhs=[h for h in rhs if fixed_rhs(f,g,h,q,m,j)]

        restriction=data['primeRestriction']; off=int(restriction['root'])
        assert roots(f,p)==([off],False)
        v=coefficients(f,[p,off,0,1])
        assert restriction['e']==2 and all(y%(p*p)==0 for y in v)
        vals=[(y//(p*p))%p for y in v]
        assert vals==list(map(int,restriction['unit'])) and vals[0] and vals[1:]==[0]*4
        fourth={vals[0]*pow(y,4,p)%p for y in range(1,p)}
        rhs=[h for h in rhs if h%p or (h%(p*p)==0 and (h//(p*p))%p in fourth)]
        assert sorted(rhs)==sorted(map(int,data['unitCases']))
        for h in rhs:
            choices=data['unitCases'][str(h)]
            assert len(choices)==1
            z=choices[0]; cur=f; target=h
            for rv,o0,p0,d0 in z['ops']:
                q,off,div=map(int,(p0,o0,d0))
                common=math.gcd(math.gcd(*cur),target)
                cur=[v//common for v in cur]; target//=common
                assert target%q==0 and roots(cur,q)==(([],True) if rv else ([off],False))
                if rv: assert off==0
                cur=coefficients(cur,[0,1,q,0] if rv else [q,off,0,1])
                assert target%div==0 and all(v%div==0 for v in cur)
                cur=[v//div for v in cur]; target//=div
            assert cur==list(map(int,z['F'])) and target==1
            m=list(map(int,z['change']))
            assert abs(m[0]*m[3]-m[1]*m[2])==1
            assert coefficients(cur,m)==list(map(int,z['reduced']))
        print(f'{j:+d}, class {i}: remaining authoritative unit cases {sorted(rhs)}')
    print(f'{j:+d}: all {len(models)} nonneutral classes verified')

if __name__=='__main__':
    for midpoint in [-267,-269,269]:
        verify_fiber(midpoint)
