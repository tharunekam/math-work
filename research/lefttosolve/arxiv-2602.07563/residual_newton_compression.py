"""N-state zero matrix from the independently derived residual Newton system.

This performs exact algebra only and establishes no uniform spectral bound.
"""
from __future__ import annotations
import json
import sympy as s


def build(k,m):
    m=s.sympify(m)
    states=[(a,h) for a in range(1,k) for h in range(1,k-a+1)]
    index={v:i for i,v in enumerate(states)}
    N=len(states)
    K=s.zeros(N);T=s.zeros(N);b=s.zeros(N,1);ell=s.zeros(1,N)
    for v,(a,h) in enumerate(states):
        vscale=m/(m-a)
        T[v,v]=vscale*h/(a+h)
        if h>1:
            T[v,index[a,h-1]]=vscale/(a+h)
        else:
            b[v]=vscale/(a+1)
            ell[v]=a/m
            for r in range(1,a):
                T[v,index[r,1]]=vscale/(a+1)*r/m
        if a>1:
            factor=s.Rational(a,a+h)*s.Rational(a-1,a)**h
            K[v,index[a-1,h]]=factor
            K[v,index[a-1,h+1]]=factor*(a-1)/m*(h+1)
    A=(s.eye(N)-K).inv()*T
    q=(s.eye(N)-K).inv()*b
    C=(A-q*ell).applyfunc(s.factor)
    for row,(a,h) in enumerate(states):
        expected=m/(a*(a+1))*sum(s.Rational(r)/(m-r) for r in range(1,a+1)) if h==1 else 0
        assert s.cancel(q[row]-expected)==0
        if h==1:
            diagonal=(1-sum(s.Rational(r)/(m-r) for r in range(1,a)))/(a+1)
            assert s.cancel(C[row,row]-diagonal)==0
    return {'states':states,'K':K,'T':T,'input':b,'output':ell,'A':A,'q':q,'C':C}


def tail_basis(states,m):
    """Map c_(s,1) to sum_(r>=s) (r/m)c_(r,1), leave other h fixed."""
    N=len(states)
    Q=s.eye(N)
    for i,(a,h) in enumerate(states):
        if h==1:
            for j,(r,t) in enumerate(states):
                Q[i,j]=s.Rational(r,m) if t==1 and r>=a else 0
    return Q


if __name__=='__main__':
    from minimal_quotient import build as full_build
    z=s.Symbol('z')
    out=[]
    for k,m in [(2,2),(3,3),(3,5),(4,4),(4,6)]:
        a=build(k,m);C=a['C']
        old=full_build(k,m,k)['C']
        assert C.charpoly(z).as_expr()==old.charpoly(z).as_expr()
        Q=tail_basis(a['states'],m)
        tail=(Q*C*Q.inv()).applyfunc(s.factor)
        out.append({'parameters':{'k':k,'m':m,'n':k},
                    'characteristic_matches_old_quotient':True,
                    'states':a['states'],
                    'C':[[str(v) for v in row] for row in C.tolist()],
                    'tail_C':[[str(v) for v in row] for row in tail.tolist()],
                    'tail_negative_entries':[(i,j,str(tail[i,j])) for i in range(C.rows) for j in range(C.cols) if tail[i,j]<0]})
    print(json.dumps({'scope':'Exact residual/Newton/old quotient comparison and one fixed tail-coordinate test; no spectral theorem.','cases':out},indent=2))
