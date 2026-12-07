"""Exact rank-one zero-dynamics checks from the archived triangular recurrence."""
import json
import sympy as s


def matrices(k,m,n):
    assert 1<=k<=min(m,n)
    states=[(i,j) for i in range(k+1) for j in range(i+1)]
    index={v:r for r,v in enumerate(states)}
    d=len(states); K=s.zeros(d); T=s.zeros(d); R=s.Rational(m*n,k)
    for i,j in states:
        if i==0: continue
        r=index[i,j]; h=n-k+i
        if i==j==m:
            assert m==k
            K[r,index[i-1,j-1]]=1
            T[r,index[i,j-1]]=R/n
            continue
        if j<i: K[r,index[i-1,j]]=s.Rational(1,m-j)
        if j: K[r,index[i-1,j-1]]=1
        T[r,r]=R*s.Rational(i-j,(m-j)*h)
        if j: T[r,index[i,j-1]]=R*s.Rational(i-j+1,h)
    e=s.eye(d)[:,0]
    H=(s.eye(d)-K).inv()
    c=H*e
    S=s.diag(*c)
    A=S.inv()*H*T*S
    off=[index[i,j] for i,j in states if j<i]
    A0=A.extract(off,off)
    a=A.extract([d-1],off)
    B=A0-s.ones(len(off),1)*a
    return states,K,T,c,A,off,A0,a,B


def summary(k,m,n):
    states,K,T,c,A,off,A0,a,B=matrices(k,m,n)
    x=s.Symbol('x')
    cp=s.Poly(B.charpoly(x).as_expr(),x)
    fullzero=s.factor(cp.as_expr()/x**k)
    inv=A0.inv(); q=s.ones(len(off),1)
    chain=[]
    for r in range(1,k+2):
        q=inv*q
        chain.append({'r':r,'a_q':str((a*q)[0]),'support':[[list(states[off[i]]),str(v)] for i,v in enumerate(q) if v]})
    return {'k':k,'m':m,'n':n,'d':len(off),'minimal_candidate_size':k*(k-1)//2,'reduced_characteristic':str(fullzero),'chain':chain,'traces':[str(s.trace(B**r)) for r in range(1,7)]}

if __name__=='__main__':
    for args in [(2,2,2),(3,3,3),(3,4,5),(4,4,4),(4,5,6)]:
        print(json.dumps(summary(*args)))
