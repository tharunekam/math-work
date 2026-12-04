"""Exact necessary Padé conditions and full reconstruction for 1,v,(v-1)^2."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json,sympy as S
D=Path(__file__).resolve().parent
def at(a,i):return a[i] if 0<=i<len(a) else F(0)
def sqrt_ratio(numer,denom,length):
    result=[F(1)];squares=[F(1)]
    for i in range(1,length+1):
        sq=at(numer,i)-sum(at(denom,j)*squares[i-j] for j in range(1,min(i,len(denom)-1)+1))
        result.append((sq-sum(result[j]*result[i-j] for j in range(1,i)))/2);squares.append(sq)
    assert all(sum(at(result,j)*at(result,i-j)for j in range(i+1))==squares[i]for i in range(length+1))
    return result
def main():
    v=S.Symbol('v');out=[]
    for d in range(3,16,2):
        l=(d-1)//2
        for root in [0,2]:
            A=v-root;B=v*v-3*v+1
            s1=sqrt_ratio([1,-root],[1,-3,1],d)
            s2=sqrt_ratio([1,-2,1],[1,-3,1],d)
            def row(series,n):return [at(series,n-i)for i in range(l+1)]
            rows=[row(s,n) for s in (s1,s2) for n in range(l+1,d)]
            rows.append([x-y for x,y in zip(row(s1,d),row(s2,d))])
            mat=S.Matrix(rows);_,piv=mat.T.rref()
            label={'degree':d,'odd_roots_A':str(A),'odd_roots_B':str(B),'odd_roots_C':str(S.expand(A*B)),'matrix_shape':list(mat.shape)}
            if len(piv)==l+1:
                det=mat[list(piv),:].det();assert det
                label.update(proof='full column rank',minor_rows=list(piv),minor_determinant=str(det))
            else:
                vecs=mat.nullspace();sol=[]
                for f in vecs:
                    if not f[0]:continue
                    assert len(vecs)==1
                    f=f/f[0];e=sum(f[i]*at(s1,d-i) for i in range(l+1))
                    if not e:continue
                    lead=1/(2*e);fp=sum(z*v**(l-i)for i,z in enumerate(f))
                    X=S.factor(-1+lead*A*fp**2)
                    val=S.factor((1+X)*(1+v*X)*(1+(v-1)**2*X))
                    c,fac=S.factor_list(val)
                    if S.sqrt(c).is_Rational and all(n%2==0 for q,n in fac):sol.append(str(X))
                label.update(proof='reconstructed remaining nullspace',nullspace_dimension=len(vecs),solutions=sol)
            out.append(label)
    result={'curves':'(1,v,(v-1)^2)','max_odd_degree':15,'B_unit_cases':'Excluded for every d>=3 by factorization of ((v-1)f-h)((v-1)f+h) into a nonzero linear polynomial.','B_quadratic_cases':out}
    p=D/'polynomial-section-result.json';p.write_text(json.dumps(result,indent=2)+'\n')
    print([(r['degree'],r['odd_roots_A'],r['proof'],r.get('solutions'))for r in out])
if __name__=='__main__':main()
