"""Exact last-row observability reduction; research algebra, no Lean claim."""
from __future__ import annotations

import json
import sympy as s

from minimal_quotient import terminal_row, falling


def unscaled_j(k, m, n):
    """Return Jhat=R*J, qhat=R*q and terminal row, using exact arithmetic."""
    m, n = s.sympify(m), s.sympify(n)
    D = k*(k+1)//2
    J = s.zeros(D)
    for i in range(1, k+1):
        at = i*(i-1)//2
        U = s.diag(*[i-j for j in range(i)])
        for j in range(1, i):
            U[j,j-1] = (m-j)*(i-j+1)
        J[at:at+i, at:at+i] = (n-k+i)*U.inv()*s.diag(*[m-j for j in range(i)])
        if i > 1:
            V = s.zeros(i, i-1)
            for j in range(i-1):
                V[j,j] = 1
                if j:
                    V[j,j-1] = m-j
            V[i-1,:] = terminal_row(i-1,m)
            V[i-1,i-2] += m-i+1
            prev = (i-1)*(i-2)//2
            J[at:at+i, prev:prev+i-1] = -(n-k+i)*U.inv()*V
    q = s.zeros(D,1)
    q[0] = n-k+1
    ell = s.zeros(1,D)
    ell[0,D-k:D] = terminal_row(k,m)
    return J.applyfunc(s.factor), q, ell


def early_coordinate_quotient(k,m,n, include_inverse=True):
    m,n=s.sympify(m),s.sympify(n)
    J,q,ell=unscaled_j(k,m,n)
    D=J.rows
    N=D-k
    gain=(-1)**(k-1)*falling(m,k)*falling(n,k)/s.factorial(k)
    # Cayley-Hamilton on the last block removes the dependent last-row
    # coordinates without solving its observability equations.
    f=ell
    for j in range(k):
        beta=n*(m-j)/(k-j)
        f=(f*(J-beta*s.eye(D))).applyfunc(s.factor)
    assert f[:,N:]==s.zeros(1,k)
    f=(f[:,:N]/gain).applyfunc(s.factor)
    H=(J[:N,:N]-q[:N,:]*f).applyfunc(s.factor)
    ans={'Jhat':J,'qhat':q,'ell':ell,'gain_hat':gain,
         'feedback_row':f,'H_early':H}
    if include_inverse and N:
        A=J[:N,:N].inv().applyfunc(s.factor)
        c=(A*q[:N,:]).applyfunc(s.factor)
        denominator=s.factor(1-(f*c)[0])
        assert s.cancel(denominator-n**k/falling(n,k))==0
        C=(m*n/k)*(A+c*(f*A)/denominator)
        C=C.applyfunc(s.factor)
        assert all(s.cancel(x)==0 for x in H*C-(m*n/k)*s.eye(N))
        ans.update({'A_early':A,'C_early':C,'sherman_morrison_denominator':denominator})
    return ans


if __name__=='__main__':
    m,n=s.symbols('m n',positive=True)
    results={}
    for k in [3,4]:
        a=early_coordinate_quotient(k,m,n)
        C=a['C_early']
        W=s.diag(*[falling(m,j) for i in range(1,k) for j in range(i)])
        results[str(k)]={
            'feedback_row':[str(s.factor(v)) for v in a['feedback_row']],
            'first_row_H':[str(s.factor(v)) for v in a['H_early'][0,:]],
            'sherman_morrison_denominator':str(a['sherman_morrison_denominator']),
            'factorial_C':[[str(s.factor(v)) for v in row] for row in (W.inv()*C*W).tolist()],
        }
    print(json.dumps(results,indent=2))
