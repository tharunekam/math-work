"""Real Abelian logarithms and integral periods for the two-real-root curves."""
import argparse
import json
from flint import acb, acb_poly, acb_mat, arb, ctx

def bound(x, digits):
    scaled = x*10**digits
    lo = scaled.lower().floor().unique_fmpz()
    hi = scaled.upper().ceil().unique_fmpz()
    assert lo is not None and hi is not None and int(hi)-int(lo)<=2
    return [str(lo), str(hi)]

def coefficients(ratio):
    return [9*ratio**2,16*ratio,0,-50*ratio,0,16*ratio,9]

def compute(ratio,digits):
    ctx.dps=digits+45
    tol=arb(10)**(-digits-15)
    f=acb_poly(coefficients(ratio))
    rev=acb_poly(coefficients(ratio)[::-1])
    roots=f.roots(tol=tol/10**8,maxprec=ctx.prec*5)
    assert len(roots)==6 and all(not x.overlaps(y) for j,x in enumerate(roots) for y in roots[:j])
    upper=sorted([r for r in roots if r.imag>0],key=lambda r:float(r.real))
    real=sorted([r.real for r in roots if r.imag.contains(0)],key=float)
    assert len(upper)==len(real)==2 and all(any(r.conjugate().overlaps(w) for w in roots) for r in roots)
    b=real[1]
    assert real[0]<-6 and -2.2<b<-2 and upper[0].real>-1 and upper[1].real>1
    assert upper[0].imag/(upper[0].real-b)>upper[1].imag/(upper[1].real-b)
    fp=f.derivative()(b)
    assert fp.imag.contains(0) and fp.real>0
    def quad(fn,l,r):
        ans=acb.integral(fn,l,r,rel_tol=tol,abs_tol=tol,deg_limit=max(160,2*digits),eval_limit=1000000,depth_limit=128)
        assert ans.is_finite()
        return ans
    cycles=[]
    for u in upper:
        others=[r for r in roots if not (r.overlaps(b) or r.overlaps(u))]
        assert len(others)==4
        slopes=[(u-b)/(b-r) for r in others]
        assert all(not q.imag.contains(0) for q in slopes)
        def arc(s,k,an):
            h=(1+s.sin())/2
            t=b+(u-b)*h
            z=(u-b).sqrt()/fp.real.sqrt()
            for q in slopes:z/=(1+q*h).sqrt(analytic=an)
            return z*(t if k else 1)
        cycles.append([2*quad(lambda s,an:arc(s,k,an),-arb.pi()/2,arb.pi()/2) for k in range(2)])
    P=acb_mat([[2*cycles[j][i].real for j in range(2)] for i in range(2)])
    V=acb_mat([[cycles[0][i].conjugate(),cycles[1][i].conjugate(),cycles[1][i],cycles[0][i]] for i in range(2)])
    omega=acb_mat([[int(i<j)-int(i>j) for j in range(4)] for i in range(4)])
    assert omega.det()==1
    isotropic=V*omega.inv()*V.transpose()
    assert all(isotropic[i,j].contains(0) for i in range(2) for j in range(2))
    H=(V*omega.inv()*V.conjugate().transpose())*acb(0,arb(-1)/2)
    assert all(H[i,j].imag.contains(0) for i in range(2) for j in range(2))
    assert H[0,0].real>0 and H.det().real>0
    M=H.inv()*2
    a=arb(ratio).root(5)
    assert 1<a<2 and a**3<ratio
    axis=[-2,-1,arb(-1)/2,1,a,2,4]
    left_sums=[]
    right_sums=[]
    rest=[r for r in roots if not r.overlaps(b)]
    for k in range(2):
        def start(s,an):
            t=b+(-2-b)*s*s
            pol=acb(9)
            for r in rest:pol*=t-r
            return 2*(-2-b).sqrt()*(t if k else 1)/pol.sqrt(analytic=an)
        left_sums.append(quad(start,0,1))
        parts=[quad(lambda t,an:(t if k else 1)/f(t).sqrt(analytic=an),l,h) for l,h in zip(axis,axis[1:])]
        parts.append(quad(lambda s,an:(1 if k else s)/rev(s).sqrt(analytic=an),0,arb(1)/4))
        assert all(v.imag.contains(0) for v in [left_sums[-1]]+parts)
        right_sums.append([sum(parts[j:]).real for j in range(len(parts))])
    K=[left_sums[k].real+right_sums[k][0] for k in range(2)]
    ids=[1,3,0,5]+([2] if ratio in (6,12) else [])
    logs=[[-2*right_sums[k][j] for k in range(2)] for j in ids]
    logs.append([-4*v for v in K])
    logs.append([2*(right_sums[k][4]-2*K[k]) for k in range(2)])
    def enc(m):return [[bound(m[i,j].real,digits) for j in range(2)] for i in range(2)]
    return {'denominator_power_of_ten':digits,'real_period_columns':enc(P),'inverse_real_period_matrix':enc(P.inv()),
            'canonical_2theta_hermitian_matrix':enc(M),'two_point_logs_rows':[[bound(v,digits) for v in row] for row in logs]}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('ratio',type=int,choices=(4,6,12))
    parser.add_argument('--digits',type=int,default=64)
    opt=parser.parse_args()
    print(json.dumps(compute(opt.ratio,opt.digits),indent=2))
