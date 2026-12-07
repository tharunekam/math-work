"""Exact stage-operator identities. No floating-point or spectrum fitting."""
import json
import sympy as s
from exact_compression import matrices
from minimal_quotient import terminal_row


def stage_parts(k,m):
    st,K,T,c,_,off,_,_,_=matrices(k,m,k)
    H=(s.eye(len(st))-K).inv();D=len(off)
    cc=c.extract(off,[0]);ell=s.zeros(1,D)
    ell[0,D-k:D]=terminal_row(k,m)
    assert (ell*cc)[0]==1
    A=[];B=[];rows=[];b=[]
    for i in range(1,k+1):
        Ti=s.zeros(len(st));w=s.Rational(m,i)
        for j,state in enumerate(st):
            if state[0]==i:Ti[j,:]=T[j,:]/w
        full=H*Ti
        Ai=full.extract(off,off)
        ai=full.extract([len(st)-1],off)
        assert ai==ell*Ai
        Bi=Ai-cc*ai
        A.append(Ai);B.append(Bi);rows.append(ai);b.append(Bi*cc)
    return A,B,cc,ell,rows,b


def mat_strings(M):return [[str(v) for v in row] for row in M.tolist()]


def main():
    k=m=4
    A,B,c,ell,a,b=stage_parts(k,m);D=len(c)
    L=[sum(s.Rational(1,r) for r in range(m-i+1,m+1)) for i in range(1,k+1)]
    G=[L[i]/(m-i)-sum(s.Rational(1,r*r) for r in range(m-i,m+1)) for i in range(k)]
    for i in range(k):
        assert (a[i]*c)[0]==L[i]
        for j in range(i+1,k):
            assert A[i]*A[j]==s.zeros(D)
            assert B[i]*B[j]==-b[i]*a[j]
            assert s.trace(B[i]*B[j])==G[i]
            for l in range(j+1,k):
                assert s.trace(B[i]*B[j]*B[l])==-L[j]*G[i]
    z=s.Symbol('z');isolated=B[2]
    char=isolated.charpoly(z).as_expr()
    assert s.expand(char-z**(D-2)*(z**2-s.Rational(5,6)*z+s.Rational(3,16)))==0
    powers=[s.trace(isolated**r) for r in range(1,8)]
    assert powers[5]==-s.Rational(1633,1492992)
    # Independent direct queue derivation of the isolated marginal numerator.
    # Entry distribution into stage three of m=4 is (5/24,5/12,3/8).
    u=s.Symbol('u');F=[s.Integer(1)]
    for h in range(1,4):F.append(s.cancel((1+h*F[-1])/(1+h-u*h)))
    marginal=s.cancel(5*F[1]/24+5*F[2]/12+3*F[3]/8)
    denominator=s.prod(1-u*s.Rational(h,h+1) for h in range(1,4))
    numerator=s.cancel(marginal*denominator)
    assert s.expand(numerator-(1-s.Rational(5,6)*u+s.Rational(3,16)*u**2))==0
    prefix=[];M=s.zeros(D)
    for X in B:M=M+X;prefix.append(M)
    budgets=[sum(s.Rational(h,m-i+h)**2 for h in range(1,i+1)) for i in range(1,k+1)]
    prefgram=s.Matrix(k,k,lambda i,j:s.trace(prefix[i]*prefix[j]))
    assert all(prefgram[i,j]==sum(budgets[:i])+(j-i)*sum(G[:i+1]) for i in range(k) for j in range(i,k))
    for i,P in enumerate(prefix,1):
        expected=z**(D-i*(i-1)//2)*s.prod(z-s.Rational(h,m-j+h) for j in range(1,i) for h in range(1,j+1))
        assert s.expand(P.charpoly(z).as_expr()-expected)==0
    x,y,t=s.symbols('x y t');poly=s.Poly(s.trace((x*prefix[1]+y*prefix[2]+t*prefix[3])**3).expand(),x,y,t)
    assert len(poly.terms())==10 and all(v>0 for _,v in poly.terms())
    print(json.dumps({'status':'PASS_EXACT_STAGE_OPERATOR_ALGEBRA','scope':'Uniform stage-product formulas, and an exact counterexample to one stronger stage-profile lift. No full disk claim.',
       'case':{'k':k,'m':m},'stage_means':[str(v) for v in L],'offdiagonal_trace_gram':[str(v) for v in G],
       'stage_support_products':True,'rank_one_products':True,'negative_oriented_triple':{'indices':[2,3,4],'trace':str(s.trace(B[1]*B[2]*B[3]))},
       'isolated_stage3':{'direct_queue_marginal':str(marginal),'common_denominator_numerator':str(numerator),'unreduced_characteristic':str(s.factor(char)),
          'power_traces_1_to_7':[str(v) for v in powers],'negative_sixth_trace':str(powers[5])},
       'prefix_gram':mat_strings(prefgram),'prefix_spectra_match_earlier_stage_poles':True,
       'single_cubic_prefix_check_not_uniform':str(poly.as_expr())},indent=2))


if __name__=='__main__':main()
