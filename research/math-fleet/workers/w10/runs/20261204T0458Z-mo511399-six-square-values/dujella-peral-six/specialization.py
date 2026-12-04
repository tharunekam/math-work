"""Uniform rational-parameter height bounds from the first two displayed sections."""
import sympy as s,math,itertools,json
from pathlib import Path
D=Path(__file__).resolve().parent
t=s.symbols('t');h=t/100;z=100*h-1;e=20*h-1;f=80*h+1;g=400*h-31;k=500*h-41
L=2000*h*h-200*h+9
rs0=[0,f*k*L,e*z*z*g]
p0=[z*z*f*k/9,z*f*g*k/9]
raw=[*rs0];charts=[]
for pole in [None,*rs0]:
    xs=p0 if pole is None else [s.cancel(pole+s.prod(pole-r for r in rs0 if r!=pole)/(x-pole)) for x in p0]
    charts.append(xs);raw+=xs
den=s.ilcm(*[s.denom(k) for x in raw for k in s.Poly(x,t).all_coeffs()])
integer=lambda x:s.Poly(s.expand(x*den),t,domain=s.ZZ)
rs=list(map(integer,rs0))
def bernstein(p,deg):
    # The homogeneous p(P,Q) divided by (P+Q)^degree has Bernstein coefficients a_k/binom(d,k).
    return [s.Rational(p.nth(k),s.binomial(deg,k))for k in range(deg+1)]
def halves(vals):
    levels=[vals]
    while len(levels[-1])>1:
        vv=levels[-1];levels.append([(a+b)/2 for a,b in zip(vv,vv[1:])])
    return [v[0]for v in levels],[v[-1]for v in levels[::-1]]
def abs_lower(vals):return max(0,min(vals),-max(vals))
diffs=[a-b for a,b in itertools.combinations(rs,2)]
intervals=[[bernstein(p,4)for p in diffs]]
for i in range(8):
    nxt=[]
    for iv in intervals:
        halves_by_poly=[halves(bc) for bc in iv]
        nxt+=list(zip(*halves_by_poly))
    intervals=nxt
lower=min(max(map(abs_lower,iv)) for iv in intervals)
assert lower>0
def ceilroot(q,n):
    k=int(s.integer_nthroot(int(s.ceiling(q)),n)[0])
    return k+int(bool(k**n<q))
def info(a,b):
    common=s.gcd(a,b);pa=a.exquo(common);pb=b.exquo(common)
    # Homogeneous gcd includes any surplus Q power at infinity when both ordinary
    # polynomials have degree below four.
    degree=4-max(pa.degree(),pb.degree())
    residual_degree=4-degree
    hbound=max(map(abs,bernstein(common,degree)))
    # Homogeneous degree-e Sylvester resultant, including leading coefficients
    # if just one residual polynomial has lower ordinary degree.
    res=abs(int(s.resultant(pa.as_expr(),pb.as_expr(),t)))
    if pa.degree()<residual_degree:res*=abs(int(pb.LC()))**(residual_degree-pa.degree())
    if pb.degree()<residual_degree:res*=abs(int(pa.LC()))**(residual_degree-pb.degree())
    assert res>0 and residual_degree>0
    B=ceilroot(s.Rational(res)*hbound/lower,residual_degree)
    return dict(common=str(common.as_expr()),homogeneous_common_degree=degree,remaining_degree=residual_degree,resultant=res,max_common_bernstein=str(hbound),P_plus_Q_bound=B)
if __name__=='__main__':
    rows=[]
    for i,j in itertools.product(range(4),repeat=2):
        ps=[integer(charts[i][0]),integer(charts[j][1])]
        zz=[info(ps[0]-r,ps[1]-r) for r in rs]
        rows.append(dict(point1_translate=i,point2_translate=j,branches=zz))
        print(i,j,[(z['remaining_degree'],z['resultant'],z['P_plus_Q_bound'])for z in zz])
    out=dict(parameter='10w=p/q, P=p²,Q=q², t=P/Q',coordinate_scale=int(den),dyadic_intervals=256,uniform_spread_lower=str(lower),rows=rows)
    (D/'specialization.json').write_text(json.dumps(out,indent=2)+'\n')
