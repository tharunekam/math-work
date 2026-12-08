"""Independent exact readback of the n=5 and n=6 modular factor certificates."""
from collections import Counter
from itertools import combinations
from math import factorial, gcd, prod
from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).parent
w = sp.Symbol("w")

def matchings(n):
    # Dyck words, independently of the recursive chord enumerator.
    out=[]
    for starts in combinations(range(2*n),n):
        starts=set(starts);stack=[];u=[-1]*(2*n)
        for i in range(2*n):
            if i in starts:stack.append(i)
            elif stack:
                j=stack.pop();u[i]=j;u[j]=i
            else:break
        else:
            assert not stack
            out.append(tuple(u))
    return out

def cycles(p):
    left=set(range(len(p)));ls=[]
    while left:
        a=next(iter(left));b=a;k=0
        while b in left:
            left.remove(b);b=p[b];k+=1
        ls.append(k)
    return tuple(sorted(ls))

def rational_blocks(n):
    us=matchings(n); N=len(us); index={u:i for i,u in enumerate(us)}
    eye=sp.eye(N);rr=[];ss=[]
    for u in us:
        rr.append(index[tuple((u[(i-1)%(2*n)]+1)%(2*n) for i in range(2*n))])
        ss.append(index[tuple((-u[(-i)%(2*n)])%(2*n) for i in range(2*n))])
    R=eye[:,rr]; S=eye[:,ss];parts={}
    odds=[[u[2*i]//2 for i in range(n)] for u in us]
    inv=[[uu.index(i) for i in range(n)] for uu in odds]
    for i,a in enumerate(inv):
        for j,b in enumerate(odds):
            t=cycles([a[v] for v in b])
            if t not in parts:parts[t]=sp.zeros(N)
            parts[t][i,j]=1
    if n==5:
        c=R**5; L=R**2
        cyc=sum((L**j for j in range(5)),sp.zeros(N))
        ps={k:(eye+v*c)*(eye+s*S)*(cyc if yes else 5*eye-cyc) for k,v,s,yes in
            [('mmtriv',-1,-1,True),('pptriv',1,1,True),('mpnon',-1,1,False),('ppnon',1,1,False)]}
    else:
        # Möbius inversion of invariants for powers of R.
        ps={}
        for d in sp.divisors(12):
            E=sum((int(sp.mobius(d//t))*sp.Rational(t,12)*sum((R**(j*t) for j in range(12//t)),sp.zeros(N)) for t in sp.divisors(d)),sp.zeros(N))
            for s in ([1,-1] if d<3 else [1]):ps[f'{d}:{s}']=(eye+s*S)*E/2
    answer={}
    for k,P in ps.items():
        B=sp.Matrix.hstack(*P.columnspace())
        rows=list(B.T.rref()[1]);I=B[rows,:].inv()
        answer[k]={}
        for t,A in parts.items():
            C=I*(A*B)[rows,:];assert B*C==A*B
            answer[k][t]=C
    return answer

def interpolate_at_first_integers(values,p):
    # Lagrange interpolation using synthetic division of ∏(X-i).
    D=len(values)-1;g=[1]
    for i in range(D+1):
        g=[((g[j-1] if j else 0)-i*(g[j] if j<len(g) else 0))%p for j in range(len(g)+1)]
    coeff=[0]*(D+1)
    for i,v in enumerate(values):
        den=(-1)**(D-i)*factorial(i)*factorial(D-i)
        a=v*pow(den,-1,p)%p
        hi=0
        for j in reversed(range(D+1)):
            hi=(g[j+1]+i*hi)%p
            coeff[j]=(coeff[j]+hi*a)%p
    return sp.Poly.from_list(coeff[::-1],w,modulus=p)

def evaluate(sets,at,values,p,m):
    # Different determinant backend from batched Gaussian elimination in the discovery.
    D=sp.GF(p);sz=next(iter(sets.values())).rows
    C=[sp.zeros(sz) for _ in range(m+1)]
    for t,A in sets.items():C[t.count(at)]+=prod(values[v] for v in t if v!=at)*A
    mats=[A.applyfunc(lambda q:int(q.p)*pow(int(q.q),-1,p)%p).to_DM().convert_to(D) for A in C]
    vals=[]
    for i in range(m*sz+1):
        A=mats[-1]
        for B in reversed(mats[:-1]):A=A.scalarmul(D(i))+B
        vals.append(int(A.det())%p)
    return interpolate_at_first_integers(vals,p)

def main():
    b5=rational_blocks(5)
    for t in json.loads((HERE/'irreducible-certificates.json').read_text()):
        p=t['prime'];b=t['block'];d=t['w_degree']
        A=b5[b];assert A[(5,)].det()==int(t['leading_coefficient'])
        v={1:1,**dict(zip(range(2,5),t['specialize_p2_p3_p4'])),5:w}
        mat=sum((prod(v[j] for j in part)*M for part,M in A.items()),sp.zeros(d))
        f=sp.Poly(mat.to_DM().domain.to_sympy(mat.to_DM().det()),w,modulus=p)
        assert f.degree()==d and f.is_irreducible
        assert [int(c)%p for c in f.monic().all_coeffs()]==t['monic_coefficients_high_first']
        print('n=5',b,d,'verified',flush=True)
    b6=rational_blocks(6)
    cert=json.loads((HERE/'n6-modular-screens.json').read_text())
    for k,row in cert.items():
        D=6*row['block_dimension'];possible=set(range(1,D//2+1))
        for t in row['tests']:
            p=t['p']; values=dict(zip(range(2,7),t['p2_through_p6']))
            f=evaluate(b6[k],1,values,p,6)
            assert f.degree()==D and f.LC()==1
            factors=f.factor_list()[1]
            degrees=sorted(h.degree() for h,m in factors for _ in range(m))
            assert degrees==t['factor_degrees']
            choices={0}
            for d in degrees:choices|={a+d for a in choices}
            possible&=choices
        assert not possible
        print('n=6',k,D,'verified',flush=True)
if __name__=='__main__':main()
