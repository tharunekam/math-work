"""Certify candidate integral roots of all six rational interpolation types."""
from math import gcd,isqrt
from collections import Counter
import json
from flint import fmpz_mat
from conic_sections import P,root,vec
from conic_divisors import g0,coeff_bound
from conic_runge import div_order
from conic_branches import sign_at_endpoint
from hermite_divisors import check as divisor_test
from hermite_remaining import square_gap,finite

def absolute_bound(p):
    return sum(abs(int(c))*6**i for i,c in enumerate(p.coeffs()))

def cluster(H):
    C,b,A=H
    h,rem=divmod(div_order(A)-div_order(C),2)
    assert not rem and h>0
    e=div_order(C)
    B=[]
    for j,p in enumerate(H):
        q,r=divmod(p,g0**(e+h*j));assert not r
        B.append(q)
    B0,B1,B2=B
    assert B2%g0
    one=P([1]);zero=P();m=P([0,1])
    for K in range(2,6):
        d=max(3*h+1,h*K)
        # B2^j y^j is a linear function of y at a zero of the transformed quadratic.
        powers=[(one,zero)]
        for j in range(K):
            a,b=powers[-1];powers.append((-B0*b,B2*a-B1*b))
        basis=[];cols=[];mod=g0**(d+1)
        for j,(a,b) in enumerate(powers):
            for i in range(2*(d-h*j)+1):
                fac=(m**i)*B2**(K-j);u,v=fac*a,fac*b
                basis.append((j,i,u,v))
                cols.append([int(p[k]) for p in (u%mod,v%mod) for k in range(2*d+2)])
        ker,count=fmpz_mat(list(map(list,zip(*cols)))).nullspace()
        for column in range(count):
            c=[int(ker[i,column]) for i in range(len(basis))];div=gcd(*c)
            c=[z//div for z in c]
            remainder=[sum((z*item[t] for z,item in zip(c,basis)),start=zero) for t in [2,3]]
            if not any(remainder):continue
            a,rr=divmod(remainder[0],mod);b,ss=divmod(remainder[1],mod)
            assert not rr and not ss
            resultant=B2*a*a-B1*a*b+B0*b*b
            if not resultant:continue
            ps=[zero for j in range(K+1)]
            for z,(j,i,u,v) in zip(c,basis):ps[j]+=z*m**i
            assert all(p.degree()<=2*(d-h*j) for j,p in enumerate(ps))
            H2,K2=coeff_bound(B2)
            max_y=1+2*H2*(absolute_bound(B0)+absolute_bound(B1))
            upper=32**(d+1)*(2*H2)**K*(absolute_bound(a)+absolute_bound(b)*max_y)
            _,tail=sign_at_endpoint(resultant)
            cutoff=max(isqrt(14*H2*K2)+1,isqrt(upper)+1,tail)
            return dict(method='integral auxiliary function',h=h,d=d,K=K,
                        coefficients=[vec(p) for p in ps],**finite(H,cutoff))
    raise ArithmeticError('No separating auxiliary function at the tested degrees.')

def classify(H):
    direct=divisor_test(H)
    if direct is not None:return direct
    C,b,A=H;D=b*b-4*A*C
    assert D
    sign,B=sign_at_endpoint(D)
    if sign<0:return dict(method='negative discriminant',**finite(H,B))
    gap=square_gap(H,D)
    if gap is not None:return gap
    return cluster(H)

def run():
    rows=json.loads((root/'rational-interpolation.json').read_text());out=[]
    for i,row in enumerate(rows):
        H=list(map(P,row['K']));v=classify(H)
        found=list(v.get('new_inputs',[]))
        found.extend([t,x] for t,x,known in v.get('positive',[]) if not known)
        valid=[]
        for t,x in found:
            val=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
            if isqrt(val)**2==val:valid.append([t,x,isqrt(val)])
        out.append(dict(id=i,classification=v,new_square_inputs=valid))
        if i%20==0 or 'coefficients' in v or valid:print(i,v.get('method',v.get('reason')),valid,flush=True)
    assert len(out)==456
    (root/'rational-interpolation-checked.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(dict(Counter(r['classification'].get('method',r['classification'].get('reason')) for r in out)),flush=True)
    print('New square inputs',[(r['id'],r['new_square_inputs']) for r in out if r['new_square_inputs']],flush=True)
if __name__=='__main__':run()
