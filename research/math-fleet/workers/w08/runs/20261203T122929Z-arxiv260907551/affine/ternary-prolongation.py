"""Formal first prolongation of the quartic, exact over Q for specific ternary cubics."""
from itertools import combinations_with_replacement as cr, product
from functools import lru_cache
import sympy as sp

dim=3
cubics=list(cr(range(dim),3))
quartics=list(cr(range(dim),4))
dirs=list(cr(range(dim),2))
c=len(cubics)
I=lambda u:cubics.index(tuple(sorted(u)))
Q=lambda u:quartics.index(tuple(sorted(u)))

@lru_cache(maxsize=128)
def symbol(coeff):
    # Derivative slots labeled (base direction, symmetric cubic triple).
    S=sp.zeros(dim*len(quartics),dim*c)
    for o,i,j,l,r,k in product(range(dim),repeat=6):
        S[o*len(quartics)+Q((i,l,r,k)),l*c+I((j,r,k))]+=2*coeff[I((o,i,j))]
        S[o*len(quartics)+Q((r,k,i,j)),l*c+I((o,i,j))]+=5*coeff[I((l,r,k))]
        S[o*len(quartics)+Q((l,i,r,k)),l*c+I((o,i,j))]-=4*coeff[I((j,r,k))]
    return S

def prolong(coeff):
    S=symbol(tuple(coeff))
    basis=S.nullspace()
    A=sp.zeros(dim*S.rows,len(dirs)*c)
    for x in range(dim):
        for d in range(dim):
            i=dirs.index(tuple(sorted([x,d])))
            A[x*S.rows:(x+1)*S.rows,i*c:(i+1)*c]=S[:,d*c:(d+1)*c]
    eta=list(cr(range(len(basis)),2))
    rhs=sp.zeros(A.rows,len(eta))
    for j,(a,b) in enumerate(eta):
        for x in range(dim):
            R=symbol(tuple(basis[a][x*c:(x+1)*c]))*basis[b]
            if a!=b:
                R+=symbol(tuple(basis[b][x*c:(x+1)*c]))*basis[a]
            rhs[x*S.rows:(x+1)*S.rows,j]=R
    # Eliminate all Hessian columns, retaining row conditions on products of
    # first-derivative coordinates. The sign of the rhs does not affect them.
    out,piv=A.row_join(rhs).to_DM().rref()
    rankA=len([i for i in piv if i<A.cols])
    rows=out.to_Matrix()[rankA:len(piv),A.cols:]
    return basis,eta,rows,rankA

if __name__=='__main__':
    seeds={'xyz':{(0,1,2):1},'pure_x3':{(0,0,0):1},'x3_yz2':{(0,0,0):1,(1,2,2):1},
           'trace_axis':{(0,0,0):3,(0,1,1):1,(0,2,2):1},
           'harmonic_axis':{(0,0,0):2,(0,1,1):-1,(0,2,2):-1}}
    for name,values in seeds.items():
        basis,eta,rows,rankA=prolong([values.get(t,0) for t in cubics])
        print(name,'tangent dimension',len(basis),'Hessian rank',rankA,
              'quadratic rank',rows.rows,'terms',eta,flush=True)
        print('constraints', [list(row) for row in rows.tolist()],flush=True)
