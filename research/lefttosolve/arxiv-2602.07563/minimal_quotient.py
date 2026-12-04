"""Exact dimension k(k-1)/2 zero-dynamics quotient for the archived recurrence.

This is research algebra, not a Lean proof of the registered integral target.
No numerical eigenvalue tests are used.
"""
from __future__ import annotations

import json
import sympy as sp


def falling(x, r):
    return sp.prod(x-a for a in range(r))


def terminal_row(i, m):
    return sp.Matrix(1, i, lambda _, j: (-1)**(i-j+1)*falling(m-j, i-j))


def leading_row(i, m):
    return sp.Matrix([sp.binomial(i,j)*falling(m,j) for j in range(i)])


def build(k, m, n):
    """Build J, its nilpotent zero chain, and the exact quotient C."""
    m,n=sp.sympify(m),sp.sympify(n)
    R=m*n/k
    D=k*(k+1)//2
    states=[(i,j) for i in range(1,k+1) for j in range(i)]
    offsets={i:i*(i-1)//2 for i in range(1,k+1)}
    J=sp.zeros(D)
    block_checks=[]
    for i in range(1,k+1):
        U=sp.diag(*[i-j for j in range(i)])
        for j in range(1,i): U[j,j-1]=(m-j)*(i-j+1)
        Di=sp.diag(*[m-j for j in range(i)])
        Ji=sp.cancel((n-k+i)/R)*U.inv()*Di
        at=offsets[i]
        J[at:at+i,at:at+i]=Ji
        if i>1:
            V=sp.zeros(i,i-1)
            for j in range(i-1):
                V[j,j]=1
                if j: V[j,j-1]=m-j
            V[i-1,:]=terminal_row(i-1,m)
            V[i-1,i-2]+=m-i+1
            coupling=-sp.cancel((n-k+i)/R)*U.inv()*V
            prev=offsets[i-1]
            J[at:at+i,prev:prev+i-1]=coupling
            identity=U*leading_row(i,m)-i*V*leading_row(i-1,m)
            assert all(sp.simplify(x)==0 for x in identity)
            block_checks.append(i)
    q=sp.zeros(D,1);q[0]=(n-k+1)/R
    c=J.inv()*q
    output=sp.zeros(1,D);output[0,offsets[k]:D]=terminal_row(k,m)
    assert sp.simplify((output*c)[0]-1)==0
    B=(sp.eye(D)-c*output)*J.inv()
    z=[];v=c
    for r in range(1,k+1):
        v=J*v;z.append(v)
        assert all(sp.simplify(v[a])==0 for a,(i,j) in enumerate(states) if i>r)
        beta=(-1)**(r-1)*sp.prod(n-k+a for a in range(1,r+1))/(R**r*sp.factorial(r))
        for j in range(r):
            assert sp.simplify(v[offsets[r]+j]-beta*leading_row(r,m)[j])==0
        wanted=sp.zeros(D,1) if r==1 else z[r-2]
        assert all(sp.simplify(x)==0 for x in B*v-wanted)
    gain=sp.simplify((output*z[-1])[0])
    wanted_gain=(-1)**(k-1)*falling(m,k)*falling(n,k)/(sp.factorial(k)*R**k)
    assert sp.simplify(gain-wanted_gain)==0
    complement=[a for a,(i,j) in enumerate(states) if j>=1]
    P=sp.Matrix.hstack(*z,*[sp.eye(D)[:,a] for a in complement])
    transformed=P.inv()*B*P
    assert all(sp.simplify(x)==0 for x in transformed[k:,:k])
    C=transformed[k:,k:].applyfunc(sp.cancel)
    observations=sp.Matrix.vstack(*[output*J**r for r in range(k)])
    feedback=J-q*(output*J**k)/gain
    zero_output_basis=sp.Matrix.hstack(*observations.nullspace()) if D>k else sp.zeros(D,0)
    assert zero_output_basis.cols==D-k
    assert all(sp.simplify(x)==0 for x in observations*feedback*zero_output_basis)
    assert all(sp.simplify(x)==0 for x in B*feedback*zero_output_basis-zero_output_basis)
    return {'states':states,'J':J,'input':q,'constant':c,'output':output,'B':B,
            'zero_chain':z,'basis':P,'C':C,'gain':gain,'block_identity_checks':block_checks,
            'observations':observations,'feedback':feedback,'zero_output_basis':zero_output_basis}


def verify_against_full(k,m,n):
    from exact_compression import matrices
    ans=build(k,m,n)
    states,K,T,c,A,off,A0,a,B=matrices(k,m,n)
    S=sp.diag(*(c[i] for i in off))
    unnormalized=S*A0*S.inv()
    assert ans['J']==unnormalized.inv()
    assert ans['constant']==c.extract(off,[0])
    assert ans['B']==S*B*S.inv()
    lam=sp.Symbol('lambda')
    C=ans['C']
    poly=sp.Poly(C.charpoly(lam).as_expr(),lam)
    assert sp.expand(B.charpoly(lam).as_expr()-lam**k*poly.as_expr())==0
    kept=[i for i in range(A.rows-1)]
    full_B=A.extract(kept,kept)-sp.ones(len(kept),1)*A.extract([A.rows-1],kept)
    assert sp.expand(full_B.charpoly(lam).as_expr()-lam**(2*k)*poly.as_expr())==0
    return {'parameters':{'k':k,'m':m,'n':n},'D':k*(k+1)//2,'N':k*(k-1)//2,
            'all_matrix_and_chain_identities_exact':True,'nonzero_leading_gain':str(ans['gain']),
            'quotient_characteristic':str(poly.as_expr()),
            'quotient_matrix':[[str(C[i,j]) for j in range(C.cols)] for i in range(C.rows)]}


def main():
    cases=[(1,1,4),(2,2,2),(2,3,5),(3,3,3),(3,4,5),(4,4,4),(4,5,6)]
    results=[verify_against_full(*case) for case in cases]
    m,n=sp.symbols('m n',positive=True)
    symbolic=build(2,m,n)
    assert symbolic['C']==sp.Matrix([[sp.Rational(1,2)]])
    C44=build(4,4,4)['C']
    assert C44[5,5]==-sp.Rational(17,24)
    assert C44[4,4]==1 and C44[4,5]==-sp.Rational(149,288)
    print(json.dumps({'status':'PASS_EXACT_ALGEBRA_CHECKS','scope':'Finite exact consistency checks plus symbolic k=2 quotient; not a proof of the all-k spectral bound or of the Lean integral bridge.','cases':results,'symbolic_k2_quotient':'[1/2]','validated_dead_end':{'basis':'zero chain followed by standard coordinates (i,j) with j>=1','case':[4,4,4],'negative_diagonal':'C[6,6]=-17/24','unit_diagonal_with_nonzero_off_diagonal':'C[5,5]=1; C[5,6]=-149/288','consequence':'Positive diagonal rescaling cannot make this quotient entrywise nonnegative; no positive diagonal weighted infinity or one norm is <=1.'}},indent=2))

if __name__=='__main__': main()
