"""Independent exact 3-isogeny upper bounds, Elkies--Rogers Section 3.

Source: https://arxiv.org/pdf/math/0403116, printed page 5.
Includes the special mod-9 row when the cube-free parameter has valuation 2 at 3.
Only integer arithmetic and elementary trial division are used.
"""
from fractions import Fraction


def factor_exact(n):
    assert n > 0
    ans=[]
    d=2
    while d*d<=n:
        e=0
        while n%d==0:n//=d;e+=1
        if e:ans.append((d,e))
        d=3 if d==2 else d+2
    if n>1:ans.append((n,1))
    return ans


def cube_free(n):
    k=1;c=1
    for p,e in factor_exact(n):k*=p**(e%3);c*=p**(e//3)
    assert k*c**3==n
    return k,c


def matrix_rank_mod_three(matrix):
    if not matrix:return 0
    basis={}
    for row in matrix:
        v=[x%3 for x in row]
        for j in range(len(v)):
            if not v[j]:continue
            if j in basis:
                c=v[j];v=[(x-c*y)%3 for x,y in zip(v,basis[j])]
            else:
                c=1 if v[j]==1 else 2;basis[j]=[(c*x)%3 for x in v];break
    return len(basis)


def certificate(k):
    factors=factor_exact(k)
    assert k>2 and all(e in (1,2) for p,e in factors)
    columns=[p**e for p,e in factors]
    rows=[];labels=[]
    for i,(q,e) in enumerate(factors):
        if q%3!=1:continue
        primitive=2
        while pow(primitive,(q-1)//3,q)==1:primitive+=1
        eta=pow(primitive,(q-1)//3,q)
        chars={pow(eta,j,q):j for j in range(3)}
        row=[0 if j==i else chars[pow(c,(q-1)//3,q)] for j,c in enumerate(columns)]
        row[i]=-sum(row)%3
        assert sum(row)%3==0
        labels.append(q);rows.append(row)
    if k%9 in (0,1,8):
        chars={pow(2,j,9):j%3 for j in range(6)}
        row=[0 if p==3 else chars[(p**e)%9] for p,e in factors]
        if k%9==0:
            i=next(i for i,(p,e) in enumerate(factors) if p==3)
            assert factors[i][1]==2
            row[i]=-sum(row)%3
        labels.append(9);rows.append(row)
    rank=matrix_rank_mod_three(rows)
    upper=len(rows)+len(columns)-2*rank-1
    return {'parameter':k,'factors':factors,'columns':columns,'row_labels':labels,'matrix':rows,'matrix_rank':rank,'rank_upper_bound':upper}


def main():
    import json
    ratios=[(2,1),(3,1),(3,2),(5,2),(5,4),(6,5),(7,1),(7,2),(8,3),(8,5),(9,2),(9,7),(11,3),(11,6),(11,7),(11,8),(11,10),(12,11)]
    for a,b in ratios:
        assert Fraction(a,b).numerator==a
        k,c=cube_free(a**3+b**3)
        out=certificate(k)
        out.update({'ratio':str(Fraction(a,b)),'nontrivial_fermat_point':[str(Fraction(a,c)),str(Fraction(b,c))]})
        print(json.dumps(out,sort_keys=True))
    for k in (1519,316,300030001,4222483867):
        print(json.dumps(certificate(k),sort_keys=True))


if __name__=='__main__':main()
