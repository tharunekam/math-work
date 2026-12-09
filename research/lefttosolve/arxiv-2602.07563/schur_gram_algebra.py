"""Exact algebra for the proposed Schur Gram certificate and determinant invariant."""
import json
from pathlib import Path
import sympy as s


def schur_gram(coefficients):
    a=list(map(s.sympify,coefficients));N=len(a)-1;assert a[0]==1
    U=s.Matrix(N,N,lambda i,j:a[j-i] if j>=i else 0)
    V=s.Matrix(N,N,lambda i,j:a[N-j+i] if j>=i else 0)
    G=U.T*U-V.T*V
    C=s.zeros(N)
    if N:
        C[0,:]=s.Matrix(1,N,lambda i,j:-a[j+1])
        for i in range(1,N):C[i,i-1]=1
    return G,C


def determinant_formula(k,m,n):
    N=k*(k-1)//2
    return s.cancel(s.prod(s.factorial(r) for r in range(1,k))/s.Integer(k)**N *
        s.prod((s.Rational(m*n,(m-a)*(n-a)))**(k-a-1) for a in range(1,k-1)))


def main():
    generic=[]
    for N in range(1,5):
        a=[s.Integer(1),*s.symbols('a1:'+str(N+1))]
        G,C=schur_gram(a);v=G[:,N-1]
        assert all(s.expand(x)==0 for x in G-C.T*G*C-v*v.T)
        generic.append(N)
    prior=json.loads((Path(__file__).parent/'exact-checks.json').read_text())
    det_checks=[]
    for row in prior['cases']:
        k,m,n=(row['parameters'][name] for name in ['k','m','n'])
        C=s.Matrix([[s.Rational(x) for x in r] for r in row['quotient_matrix']]) if k>1 else s.zeros(0)
        delta=determinant_formula(k,m,n)
        assert C.det()==delta
        det_checks.append({'k':k,'m':m,'n':n,'determinant':str(delta),'matches_existing_exact_quotient':True})
    a=[s.Integer(1),-2,3,-2,s.Rational(1,2)]
    G,C=schur_gram(a);reverse=a[::-1]
    first=[s.cancel((a[i]-a[-1]*reverse[i])/(1-a[-1]**2)) for i in range(len(a)-1)]
    assert first==[1,-s.Rational(4,3),2,-s.Rational(4,3)]
    assert s.trace(C**2)==-2
    print(json.dumps({'status':'PASS_EXACT_ALGEBRA','generic_stein_identity_checked_dimensions':generic,'determinant_matches_to_existing_results':det_checks,'positive_mixture_counterexample':{'polynomial':'(lambda^4+(lambda-1)^4)/2','coefficients':[str(x) for x in a],'first_schur_transform_coefficients':[str(x) for x in first],'next_reflection_modulus':'4/3','second_power_trace':'-2','gram_leading_principal_minors':[str(G[:r,:r].det()) for r in range(1,5)]},'uniform_full_gram_positivity_proved':False,'uniform_full_target_solved':False},indent=2))

if __name__=='__main__':main()
