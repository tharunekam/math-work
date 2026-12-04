"""Simultaneous Pade necessary conditions for polynomial sections; reconstruct and verify survivors."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import json,sys
import sympy as S
from sympy.polys.rings import ring
from sympy import ZZ
R,k=ring('k',ZZ); z,o=R.zero,R.one
M=k*k*(1-k); alpha=4*M
places={'I':alpha,'O':z,'Z':-4*k*(1-k)*(k+2),'P':4*(1-k),'Q':4*k*k*(1+k)}
chat=[o,-places['Z'],16*M*(1+k)]
def coeff(x,n):return x[n] if 0<=n<len(x) else z
def mul(x,y,N):
    return [sum((a*coeff(y,n-i) for i,a in enumerate(x) if 0<=n-i<len(y)),z) for n in range(min(N+1,len(x)+len(y)-1))]
def fromroots(names,N):
    r=[o]
    for c in names:r=mul(r,[o,-places[c]],N)
    return r
def sqrt_ratio(P,Q,N):
    # P,Q have constant term one. Scaling the series variable by 4 makes coefficients integral.
    assert P[0]==Q[0]==o
    h=[o];sqs=[o]
    for n in range(1,N+1):
        old=sum((h[i]*h[n-i] for i in range(1,n)),z)
        total=coeff(P,n)-sum((Q[i]*sqs[n-i] for i in range(1,min(n,len(Q)-1)+1)),z)
        hx=(total-old).exquo(R(2))
        h.append(hx);sqs.append(total)
    return h
def divide_linear(x,b,N):
    y=[];last=z
    for i in range(N+1):
        last=coeff(x,i)+b*last;y.append(last)
    return y
def labels():
    for e1 in [(),('I',)]:
        for e2 in [(),('O',),('Z',),('O','Z')]:
            for e3 in [(),('P',),('Q',),('P','Q')]:
                if (len(e1)+len(e2))%2==1 and (len(e1)+len(e3))%2==0:
                    yield e1+e2,e1+e3,e2+e3
def det(matrix):
    a=[row[:] for row in matrix];n=len(a);sgn=1;prev=o
    for j in range(n-1):
        ii=next((i for i in range(j,n) if a[i][j]),None)
        if ii is None:return z
        if ii!=j:a[j],a[ii]=a[ii],a[j];sgn=-sgn
        cur=a[j][j]
        for i in range(j+1,n):
            for l in range(j+1,n):
                a[i][l]=(cur*a[i][l]-a[i][j]*a[j][l]).exquo(prev)
        prev=cur
    return sgn*a[-1][-1]
def filled(d,labels):
    An,Bn,Cn=labels;N=2*d-1;l=(d-len(An))//2;j=(d+1-len(Bn))//2;h=(d+2-len(Cn))//2
    if min(l,j,h)<0:raise ValueError('negative square degree')
    A,B,C=[fromroots(names,N) for names in labels]
    S1=sqrt_ratio(A,B,N);S2=sqrt_ratio(mul(chat,A,N),C,N)
    U=divide_linear(mul(B,S1,N),alpha,N); V=divide_linear(mul(C,S2,N),places['Z'],N)
    rows=[[coeff(S1,n-i) for i in range(l+1)] for n in range(j+1,d)]
    rows+=[[coeff(S2,n-i) for i in range(l+1)] for n in range(h+1,d)]
    for n in range(d,2*d):
        rows.append([sum((U[n-e]*coeff(S1,e-i) for e in range(j+1,n+1)),z)-sum((V[n-e]*coeff(S2,e-i) for e in range(h+1,n+1)),z) for i in range(l+1)])
    return l,S1,rows

def k_eval(a,k0):
    p,q=k0.as_numer_denom();return sum(S.Integer(c)*p**e[0]/q**e[0] for e,c in a.items())
def special(d,L,k0):
    l,S1,rows=filled(d,L);matrix=S.Matrix([[k_eval(c,k0) for c in r] for r in rows]);vectors=matrix.nullspace()
    if not vectors or not any(v[0] for v in vectors):return []
    if len(vectors)>1:return [dict(k=str(k0),unresolved_dimension=len(vectors))]
    F=vectors[0]/vectors[0][0]
    c_d=sum(F[i]*k_eval(S1[d-i],k0) for i in range(l+1))
    if not c_d:return []
    al=k_eval(alpha,k0);r=al**d/(2*c_d);v=S.Symbol('v')
    f=sum(F[i]*v**(l-i)/al**i for i in range(l+1))
    A=S.prod(v-k_eval(places[name],k0)/al for name in L[0])
    x=S.factor(-1+r*A*f*f);Z0=-(k0+2)/k0;c=1+k0*k0*(1-k0)/(1+k0)*v*(v-Z0)
    expr=S.factor((1+x)*(1+v*x)*(1+c*x));num,den=S.fraction(expr);lead=S.Poly(num,v).LC()/den
    if lead<=0 or not all(S.integer_nthroot(t,2)[1] for t in lead.as_numer_denom()):return []
    if not all(e%2==0 for _,e in S.factor_list(num,v)[1]):return []
    return [dict(k=str(k0),x_v=str(x),factorization=str(expr))]
def analyze(d,L):
    l,S1,rows=filled(d,L)
    witness=None;indices=None
    # A modular evaluation selects linearly independent rows, followed by an
    # exact determinant over ZZ[k]. This changes only the choice of minor.
    prime=1000003
    for point in (17,31,59):
        pivots={}; inds=[]
        for i,row in enumerate(rows):
            values=[sum(int(c)*pow(point,e[0],prime) for e,c in t.items())%prime for t in row]
            for j,old in sorted(pivots.items()):
                c=values[j]
                if c:values=[(a-c*b)%prime for a,b in zip(values,old)]
            j=next((j for j,c in enumerate(values) if c),None)
            if j is None:continue
            inv=pow(values[j],-1,prime);pivots[j]=[v*inv%prime for v in values];inds.append(i)
            if len(inds)==l+1:break
        if len(inds)==l+1:
            indices=tuple(inds);witness=det([rows[i] for i in inds]);assert witness;break
    if witness is None:return dict(label=[''.join(t) for t in L],generic_rank_defect=True)
    expr=witness.as_expr();ks=S.symbols('k'); roots=[t for t in S.ground_roots(expr,ks) if t and abs(t)<1]
    row=dict(label=[''.join(t) for t in L],minor_rows=indices,degree=witness.degree(),candidates=list(map(str,sorted(roots))),sections=[])
    for t in sorted(roots): row['sections'].extend(special(d,L,t))
    return row
if __name__=='__main__':
    d=int(sys.argv[1]);assert d>=3 and d%2
    fn=Path(__file__).with_name(f'pade-degree-{d}.json')
    data=json.loads(fn.read_text()) if fn.exists() else []
    for L in labels():
        tag=[''.join(t) for t in L]
        if any(a['label']==tag for a in data):continue
        out=analyze(d,L);data.append(out);print(out,flush=True)
        fn.write_text(json.dumps(data,indent=2)+'\n')
