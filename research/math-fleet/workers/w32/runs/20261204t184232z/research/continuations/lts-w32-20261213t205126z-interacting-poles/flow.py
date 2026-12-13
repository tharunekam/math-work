import itertools as it, json
from math import prod as mathprod
from fractions import Fraction as F
import sympy as sp
from seed import anchors, words
x=sp.symbols('x')
def cert(ab):
    n=len(ab); c=[F(a+b,2) for a,b in ab]; d=[a*b for a,b in ab]; q=[sp.Poly((x-a)*(x-b),x) for a,b in ab]
    es=list(it.combinations(range(n),2)); A=[]; B=[]
    for i,j in es:
        e=c[j]-c[i]; f=d[j]-d[i]; R=f*f-4*c[i]*e*f+4*e*e*d[i]
        assert R==(q[j].eval(ab[i][0])*q[j].eval(ab[i][1]))
        if e:
            a=2*e/R; b=(f-4*c[i]*e)/R; z=(4*c[j]*e-f)/R
        else:
            a=0; b=F(1,f); z=-b
        assert sp.Poly((a*x+b)*q[j].as_expr()+(-a*x+z)*q[i].as_expr(),x)==sp.Poly(1,x)
        col=[0]*n; col[i]=a; col[j]=-a; A.append(col)
        col=[0]*n; col[i]=b; col[j]=z; B.append(col)
    M=sp.Matrix(A).T.col_join(sp.Matrix(B).T)
    # Independent polynomial expansion of the relation matrix.
    V=sp.Matrix([[sp.expand(sp.prod(q[k].as_expr() for k in range(n) if k not in (i,j))).coeff(x,h) for i,j in es] for h in range(2*n-3)])
    groups={a:[i for i,b in enumerate(c) if a==b] for a in set(c)}
    assert len(groups)==2
    a,b=map(len,groups.values()); dim=(a-1)*(b-1)+(a-1)*(a-2)//2+(b-1)*(b-2)//2
    assert len(M.nullspace())==dim and len(V.nullspace())==dim
    assert all(V*z==sp.zeros(V.rows,1) for z in M.nullspace())
    return dict(n=n,group_sizes=sorted([a,b]),pairs=len(es),rank=M.rank(),dimension=dim)
rows=[]
for a in range(1,6):
    for b in range(1,6):
        # distinct anchors; first group center 0, second center 1/2
        ab=[(-2*j,2*j) for j in range(1,a+1)]+[(-2*(a+j),2*(a+j)+1) for j in range(1,b+1)]
        rows.append(cert(ab))
rows.append(cert(anchors))
# Verify the seed's actual norm coincidences produce the predicted cross flows.
flows=[]
for a,b in it.combinations(words,2):
    h={(i,j):sum(a[i][k]*a[j][k]-b[i][k]*b[j][k] for k in range(2)) for i,j in it.combinations(range(4),2)}
    f=[[F(h[i,j],mathprod((r-s) for r in anchors[i] for s in anchors[j])) for j in [2,3]] for i in [0,1]]
    assert all(sum(row)==0 for row in f) and all(sum(row[j] for row in f)==0 for j in range(2))
    flows.append([[str(z) for z in row] for row in f])
print(json.dumps(dict(cases=rows,seed_flows=flows),separators=(',',':')))
