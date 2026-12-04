"""Bounded-by-proof specialization of the CRT candidates on each quadratic base."""
import json, math
from pathlib import Path
import sympy as s
from classify import v,poly,sq
HERE=Path(__file__).resolve().parent

def integral_squarepart(f):
    q, ff=f.factor_list()
    g=poly(q*q.q*q.q)
    for p,e in ff:
        if e%2: g*=p
    d,g=g.clear_denoms(convert=True)
    g*=d
    _,g=g.primitive()
    # Restore the constant squareclass lost when taking a primitive part.
    q2 = f.LC()/g.LC()
    qnum,qden = int(q2.p), int(q2.q)
    k = math.prod(int(p) for p,e in s.factorint(qnum*qden).items() if e%2)
    return (g*k).set_domain(s.QQ)

def leading_sqrt(g):
    d=g.degree()
    assert d%2==0
    lead=sq(g.LC()); assert lead is not None and lead>0
    e=d//2
    p=poly(lead*v**e)
    for j in range(e-1,-1,-1):
        rem=(g-p*p).nth(e+j)
        p+=poly(rem/(2*lead)*v**j)
    assert (g-p*p).degree()<e
    D,p=p.clear_denoms(convert=True)
    w=g*D**2-p*p
    return D,p.set_domain(s.QQ),w
def shift_positive(f,B):
    return all(z>0 for z in f.shift(B).all_coeffs())
def bound_for(g):
    d,p,w=leading_sqrt(g)
    if w.is_zero: raise ArithmeticError('already square')
    h=[2*p+sgn*w-poly(1) for sgn in (1,-1)]
    cap=1
    while not all(shift_positive(f,cap) for f in h): cap*=2
    lo=0; hi=cap
    while hi-lo>1:
        mid=(hi+lo)//2
        if all(shift_positive(f,mid) for f in h): hi=mid
        else: lo=mid
    return int(d),p,w,hi

def main():
    results=[]
    for case in json.loads((HERE/'result.json').read_text()):
        n=s.sympify(case['base_change']); a=2*n+1;b=2*a*a-1;c=n*(4*n+3)**2
        for row in case['classes']:
            for entry in row['candidates']:
                if entry['whole_square']: continue
                x=poly(s.sympify(entry['x'])); z=x.as_expr()
                f=poly((1+a*z)*(1+b*z)*(1+c*z))
                g=integral_squarepart(f)
                d,p,w,cap=bound_for(g)
                rr={'n':str(n),'x':str(z),'squarefree':str(g.as_expr()),'den':d,'dp':str(p.as_expr()),'error':str(w.as_expr()),'cap':cap}
                assert cap<=1000, 'use a separately certified strategy for a larger bound'
                pool=range(1,cap)
                hits=[]
                # g(w)=square can also follow when the dropped square factor is zero.
                # For n,x positive each factor 1+a_i*x is strictly positive.
                for t in pool:
                    N=n.subs(v,t)
                    X=x.eval(t)
                    if N < 1 or X<1 or X.q!=1:continue
                    val=int(f.eval(t))
                    if math.isqrt(val)**2==val: hits.append((t,int(N),int(X),math.isqrt(val)))
                # The finite positive integer roots of the polynomial approximation error
                # also remain eligible beyond cap.
                for root in w.ground_roots():
                    if root.q!=1 or root<cap: continue
                    N=n.subs(v,root); X=x.eval(root)
                    if N < 1 or X<1 or X.q!=1:continue
                    val=int(f.eval(root))
                    if math.isqrt(val)**2==val:hits.append((int(root),int(N),int(X),math.isqrt(val)))
                rr.update({'integer_parameters_checked_below_cap':len(pool),'hits':hits});results.append(rr)
    print(json.dumps(results,indent=2))
if __name__=='__main__': main()
