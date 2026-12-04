"""Exact validation of the uniform boundary/height formulas and fixed bases."""
import json
import sympy as s
from residual_newton_compression import build as residual_build
from minimal_quotient import build as original_build, falling


def boundary_formula(row,col,m):
    F=lambda a:sum(s.Rational(j,m-j) for j in range(1,a+1))
    if row<col:return -s.Rational(col,row*(row+1))*F(row)
    G=sum(s.Rational(1,j+1) for j in range(col+1,row+1))
    return (col*(1-F(col-1))+s.Rational(2*col**2*(col+1),m-col)*G)/(row*(row+1))


def polynomial_map(k,m):
    states=[(i,j) for i in range(1,k+1) for j in range(i)]
    labels=[(a,d-a) for d in range(k) for a in range(d+1)]
    P=s.zeros(len(states))
    for v,(a,b) in enumerate(labels):
        i=k-b
        for j in range(a,i):
            P[v,states.index((i,j))]=s.binomial(j,a)*(-1)**(j-a)*(i-j)/falling(m,j)
    return P,labels


def nested_zero_basis(k,m,n):
    D=k*(k+1)//2;N=D-k;Q=s.zeros(D)
    for r in range(1,k+1):
        ans=original_build(r,m,n)
        P,labels=polynomial_map(r,m)
        V=P*s.Matrix.hstack(*ans['zero_chain'])
        at=r*(r-1)//2
        V=V*V[at:,:].inv()
        Q[:len(labels),at:at+r]=V
    P,labels=polynomial_map(k,m)
    M=Q.inv()*P*ans['B']*P.inv()*Q
    assert M[:N,N:]==s.zeros(N,k)
    return M[:N,:N],Q,labels[:N]


def main():
    cases=[]
    for k,m in [(4,4),(5,7)]:
        a=residual_build(k,m);states=a['states'];A=a['A'];C=a['C']
        boundary=[i for i,v in enumerate(states) if v[1]==1]
        interior=[i for i,v in enumerate(states) if v[1]>1]
        H=C.extract(boundary,boundary);U=C.extract(boundary,interior)
        V=C.extract(interior,boundary);W=C.extract(interior,interior)
        for i,(st,h) in enumerate(states):
            for j,(r,g) in enumerate(states):
                if h>g+1:assert A[i,j]==0
        for i in range(k-1):
            for j in range(k-1):assert H[i,j]==boundary_formula(i+1,j+1,m)
        for i,(st,h) in enumerate([states[v] for v in interior]):
            for j in range(k-1):
                r=j+1
                expected=s.Rational(m,m-r)*s.Rational(r*r*(r+1),st*st*(st+1)*(st+2)) if h==2 and r<=st else 0
                assert V[i,j]==expected
        for j in range(4):
            excursion=U*(W**j)*V
            assert all(v>=0 for v in excursion)
            assert all(excursion[x,y]==0 for x in range(k-1) for y in range(k-1) if x<=y)
        trace_checks=[]
        for r in range(1,7):
            cutoff=max(1,r-1)
            kept=[j for j,v in enumerate(states) if v[1]<=cutoff]
            omitted=[j for j,v in enumerate(states) if v[1]>cutoff]
            expected=s.trace(C.extract(kept,kept)**r)+sum(A[j,j]**r for j in omitted)
            actual=s.trace(C**r)
            assert actual==expected
            trace_checks.append({'order':r,'height_cutoff':cutoff,'trace':str(actual)})
        correction=sum(a['q'][boundary[x]]*a['output'][boundary[y]]*(U*V)[y,x]
                       for x in range(k-1) for y in range(x+1,k-1))
        assert s.trace(C**3)==s.trace(H**3)+sum(A[j,j]**3 for j in interior)-3*correction
        cases.append({'parameters':{'k':k,'m':m,'n':k},'boundary_formula':True,
                      'skip_free_height':True,'V_formula':True,'first_four_strict_causal_excursions':True,
                      'trace_checks':trace_checks,'cubic_nonnegative_subtracted_quantity':str(correction)})
    C,Q,labels=nested_zero_basis(4,4,4)
    assert C[0,1]==-s.Rational(1,36) and C[4,4]==s.Rational(4,3)
    a=residual_build(4,4);states=a['states'];N=len(states)
    ids=[i for i,v in enumerate(states) if v[1]==1]
    T=s.eye(N)
    for pos,i in enumerate(ids):
        T[i,i]=1/a['q'][i]
        if pos:T[i,ids[pos-1]]=-1/a['q'][ids[pos-1]]
    dual=T*a['A']*T.inv()
    assert dual[states.index((3,1)),states.index((1,2))]==-s.Rational(55,832)
    print(json.dumps({'status':'PASS_EXACT_STRUCTURAL_CHECKS','scope':'No full spectral bound or Lean claim.',
                     'cases':cases,
                     'nested_zero_chain_basis_obstruction':{'parameters':[4,4,4],'monomial_powers':labels,
                         'matrix':[[str(v) for v in row] for row in C.tolist()],
                         'basis_in_shifted_polynomial_coordinates':[[str(v) for v in row] for row in Q.tolist()],
                         'diagonal_exceeding_one':'4/3'},
                     'q_normalized_boundary_difference_obstruction':{
                         'parameters':[4,4,4],'row':[3,1],'column':[1,2],'entry':'-55/832'}},indent=2))


if __name__=='__main__':main()
