"""Exact real-quadrant rank-four certificate; no coordinate sampling.

Derive and expand the widened-disk Cayley numerator over Z[M,N] where
m=4+M,n=4+N. Sign checks are on standard monomial coefficients, not on
integer finite differences. All coefficients of every pivot are inspected.
"""
from math import comb,gcd
from functools import reduce
from sympy import ZZ
from sympy.polys.rings import ring
from check_rank4_bridge import actual
import hashlib,json,sys
B,M,N=ring('M,N',ZZ)
def certificate(A=43,D=40,return_polys=False):
    p,_,_,_=actual()
    m=M+4;n=N+4
    terms=[B.zero for _ in range(7)]
    # Substitute z=(A mn/(4D))*(s-1)/(s+1), multiply (s+1)^6
    # and (4D)^6/(mn)^4. Remove a positive integer content.
    for (i,j,k),val in p.items():
        assert i+k>=4 and j+k>=4 and 0<=k<=6
        terms[k]+=int(val)*A**k*(4*D)**(6-k)*m**(i+k-4)*n**(j+k-4)
    coeffs=[]
    for rr in range(6,-1,-1):
        coeffs.append(sum(terms[k]*sum((-1)**(k-l)*comb(k,l)*comb(6-k,rr-l)
                       for l in range(max(0,rr-6+k),min(k,rr)+1)) for k in range(7)))
    content=reduce(gcd,(int(v) for g in coeffs for v in g.values()))
    coeffs=[g.exquo(B(content)) for g in coeffs]
    if return_polys=='base': return coeffs,content
    rows=[coeffs[::2],coeffs[1::2]]
    piv=[B.one,rows[1][0]]
    for rr in range(2,7):
        up,lo=rows[-2:]
        width=max(len(up),len(lo));up=up+[B.zero]*(width-len(up));lo=lo+[B.zero]*(width-len(lo))
        prev=piv[rr-3] if rr>=3 else B.one
        row=[(lo[0]*up[j]-up[0]*lo[j]).exquo(prev) for j in range(1,width)]
        rows.append(row);piv.append(row[0])
    witnesses=[coeffs[0]]+piv[1:]
    if return_polys: return witnesses,content
    report=[]
    for i,g in enumerate(witnesses):
        co=[int(v) for v in g.values()]; low=min(co); const=int(g.get((0,0),0))
        report.append(dict(pivot=i,monomials=len(co),minimum=str(low),constant=str(const),
              negative=sum(v<0 for v in co),sha256=hashlib.sha256(str(sorted(g.items())).encode()).hexdigest()))
    return report
if __name__=='__main__':
    A,D=map(int,sys.argv[1:3]) if len(sys.argv)>2 else (43,40)
    report=certificate(A,D)
    result=dict(scaled_radius=[A,D],parameter_domain='all real m,n >= 4',
                conditions='strictly positive constant and no negative standard-monomial coefficients',pivots=report)
    print(json.dumps(result,indent=2),flush=True)
    assert all(x['negative']==0 and int(x['constant'])>0 for x in report)
