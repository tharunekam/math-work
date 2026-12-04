"""Exact necessary Gram-ideal exclusions for the ten nontrivial lattice patterns.

An excluded row has no planar realization in which the displayed triple is
noncollinear. Other rows remain explicitly unresolved by this test.
"""
from pathlib import Path
from itertools import combinations
import hashlib,json,signal,time
import sympy as s
from refine_patterns import matrix

def check(row):
    p=row['points'];m=matrix(row);n=len(m);colors=sorted({m[i][j]for i in range(n)for j in range(i)})
    xs=s.symbols(f'x1:{len(colors)}');L={colors[0]:s.Integer(1),**dict(zip(colors[1:],xs))}
    def dd(i,j):return s.Integer(0) if i==j else L[m[i][j]]
    G=[[dd(0,i)+dd(0,j)-dd(i,j)for j in range(1,n)]for i in range(1,n)]
    polys=[]
    for i,j,k in combinations(range(n-1),3):
        a,b,c=G[i][i],G[j][j],G[k][k];d,e,f=G[i][j],G[i][k],G[j][k]
        q=s.expand(a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d)
        if q not in polys and q!=0:polys.append(q)
    flat=next((i,j,k)for i,j,k in combinations(range(n),3)if(p[i][0]-p[k][0])*(p[j][1]-p[k][1])==(p[j][0]-p[k][0])*(p[i][1]-p[k][1]))
    i,j,k=flat;a,b,c=dd(i,j),dd(i,k),dd(j,k);area=s.expand(2*a*b+2*a*c+2*b*c-a*a-b*b-c*c)
    u=s.symbols('inverse_area');start=time.monotonic()
    g=s.groebner(polys+[u*area-1],u,*xs,order='grevlex',domain=s.QQ)
    unit=len(g.polys)==1 and g.polys[0].as_expr()==1
    zero=next((str(x) for x in xs if g.reduce(x)[1]==0),None)
    status='excluded_unit_ideal' if unit else 'excluded_zero_length' if zero is not None else 'unresolved'
    return {'status':status,'forced_zero_length':zero,'triple':flat,'area_polynomial':str(area),'principal_minors':len(polys),'basis_size':len(g.polys),'seconds':time.monotonic()-start,'basis':[str(q.as_expr())for q in g.polys]}

if __name__=='__main__':
    base=Path(__file__).parent;rows=[r for r in json.loads((base/'no3_bisector_survivors.json').read_text())if'points'in r]
    def expired(*_):raise TimeoutError('Per-row exact Groebner limit reached')
    signal.signal(signal.SIGALRM,expired)
    for i,row in enumerate(rows):
        signal.alarm(60)
        try:out=check(row)
        except TimeoutError as e:out={'status':'unresolved_timeout','reason':str(e)}
        finally:signal.alarm(0)
        out['index']=i;out['invariant']=row['invariant'];print(json.dumps(out),flush=True)
