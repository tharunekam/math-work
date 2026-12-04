"""Independent tangent-anchor audit: matrix interpolation and interval Horner,
not Cramer's rule or Bernstein coefficients. All intervals are exact integers.
"""
import json, math, time
from pathlib import Path
import sympy as s
T=s.Symbol('T'); OLD=(4,8,17,89,4870844)
def P(f):return s.Poly(f,T,domain=s.QQ)
def nd(f):return tuple(P(x) for x in s.cancel(f).as_numer_denom())
def coeff(p):
    c=p.all_coeffs();m=s.ilcm(*[x.q for x in c],1)
    return tuple(int(x*m) for x in c)
def sign_poly(f):
    n,d=nd(f);return coeff(n*d)
def ev(p,x):
    y=0
    for c in p:y=y*x+c
    return y

def interval(p,a,b):
    # Recenter at a by exact Horner polynomial translation, then bound
    # the shifted polynomial over 0 <= y <= b-a.
    c=[0]
    for q in p:
        c=[a*c[0]+q]+[a*c[i]+c[i-1] for i in range(1,len(c))]+[c[-1]]
    lo=hi=0;w=b-a
    for q in reversed(c):
        lo,hi=min(0,lo*w)+q,max(0,hi*w)+q
    return lo,hi

def stable(p,x):
    if not any(p):return True
    d=len(p)-1
    return abs(p[0])*x**d>sum(abs(c)*x**(d-i)for i,c in enumerate(p)if i)

def check_case(pairs,h):
    S=[x+y for x,y in pairs];P0=[x*y for x,y in pairs]
    H=s.Matrix([[p,q,1]for p,q in zip(P0,S)])
    det=s.expand(H.det()); assert det!=0
    mu,nu,K=map(s.cancel,H.inv()*s.Matrix([(p-h*q)**2 for p,q in zip(P0,S)]))
    L=s.cancel(nu+h*mu);M=s.cancel(K+mu**2/4);delta=s.cancel(nu**2+4*h*h*K)
    A,B,C=map(s.cancel,[(2*mu*nu-8*h*K)/delta,4*(M-h*L)/delta,4*L/delta])
    good=[sign_poly(f)for f in [A-6,B-11,C-6,A*A-3*B,B*B-3*A*C]]
    pos=[sign_poly(delta)];nonzero=[coeff(P(det))]
    fs=[nd(f)for f in (A,B,C)];nonzero.extend(coeff(d)for n,d in fs)
    remainders=[]
    for n,d in fs:
        q,r=n.div(d)
        if r.is_zero:continue
        l=s.ilcm(*[x.q for x in q.all_coeffs()],1)
        R=l*r; remainders.append((coeff(R),coeff(R*R-d*d)))
    polys=good+pos+nonzero+[x for z in remainders for x in z]
    tail=max(OLD)+1
    while not all(stable(p,tail)for p in polys):tail*=2
    def valid(t):return t not in OLD and all(ev(p,t)>=0 for p in good) and all(ev(p,t)>0 for p in pos) and all(ev(p,t)!=0 for p in nonzero) and all(ev(r,t)==0 or ev(g,t)>=0 for r,g in remainders)
    hits=[];nodes=0
    def walk(a,b):
        nonlocal nodes
        if a>b:return
        nodes+=1
        if a==b:
            if valid(a):hits.append((a,b))
            return
        if any(a<=x<=b for x in OLD):
            m=(a+b)//2;walk(a,m);walk(m+1,b);return
        bounds={p:interval(p,a,b)for p in polys}
        if any(bounds[p][1]<0 for p in good)or any(bounds[p][1]<=0 for p in pos):return
        if any((bounds[r][0]>0 or bounds[r][1]<0)and bounds[g][1]<0 for r,g in remainders):return
        if all(bounds[p][0]>=0 for p in good)and all(bounds[p][0]>0 for p in pos)and all(bounds[p][0]>0 or bounds[p][1]<0 for p in nonzero)and all(bounds[g][0]>=0 for r,g in remainders):hits.append((a,b));return
        m=(a+b)//2;walk(a,m);walk(m+1,b)
    walk(1,tail-1)
    if valid(tail):hits.append((tail,None))
    out=[]
    for a,b in hits:
        if out and out[-1][1]+1==a:out[-1]=[out[-1][0],b]
        else:out.append([a,b])
    assert all(b is not None for a,b in out)
    n=0;exact=[]
    for a,b in out:
        for t in range(a,b+1):
            vals=[s.cancel(f.subs(T,t))for f in [A,B,C]];n+=1
            if all(v.is_Integer for v in vals):exact.append([t,*map(int,vals)])
    return dict(pairs=str(pairs),h=str(h),bands=out,size=n,integer_ABC=exact,tail=tail,nodes=nodes)

if __name__=='__main__':
    rows=[]
    for fixed in OLD:
        rest=[x for x in OLD if x!=fixed]
        for i in range(1,4):
            first=(rest[0],rest[i]);pairs=(first,tuple(x for x in rest if x not in first),(fixed,T))
            for h in (*OLD,T):
                start=time.monotonic();r=check_case(pairs,h);rows.append(r)
                print(len(rows),r['size'],r['nodes'],round(time.monotonic()-start,2),flush=True)
                Path(__file__).with_name('independent-tangent-results.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('completed',len(rows),sum(r['size']for r in rows),sum(len(r['integer_ABC'])for r in rows))
