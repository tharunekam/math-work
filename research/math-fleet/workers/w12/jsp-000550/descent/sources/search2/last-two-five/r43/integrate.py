"""Certified real Abelian periods and logarithms for y^2=f(t)."""
import argparse
import json
from flint import acb, acb_poly, arb, ctx


def bound(x, digits):
    scaled = x * 10**digits
    low = scaled.lower().floor().unique_fmpz()
    high = scaled.upper().ceil().unique_fmpz()
    assert low is not None and high is not None and int(high)-int(low) <= 2
    return [str(low), str(high)]


def determinant(m):
    return m[0][0]*m[1][1]-m[0][1]*m[1][0]


def inverse(m):
    d = determinant(m)
    return [[m[1][1]/d, -m[0][1]/d], [-m[1][0]/d, m[0][0]/d]]


def compute(digits):
    ctx.dps = digits + 45
    tol = arb(10)**(-digits-15)
    coeff = [144,192,0,-600,0,192,81]
    f = acb_poly(coeff)
    rev = acb_poly(list(reversed(coeff)))
    roots = f.roots(tol=tol/10**8, maxprec=ctx.prec*5)
    upper = sorted([r for r in roots if r.imag>0], key=lambda r: float(r.real))
    assert len(upper)==3 and all(upper[i].real.upper()<upper[i+1].real.lower() for i in range(2))

    def quad(fn, left, right):
        ans = acb.integral(fn,left,right,rel_tol=tol,abs_tol=tol,
                           deg_limit=max(160,2*digits),eval_limit=1000000,depth_limit=128)
        assert ans.is_finite()
        return ans

    cycles = []
    for j in range(2):
        a,b=upper[j:j+2]
        others = [r for r in roots if not r.overlaps(a) and not r.overlaps(b)]
        assert len(others)==4
        def arc(s,k,analytic):
            t = (a+b+(b-a)*s.sin())/2
            value = acb(1)
            for r in others:
                value *= (t-r).sqrt(analytic=analytic)
            return (t if k else 1)/(9*acb(0,1)*value)
        cycles.append([2*quad(lambda s,an:arc(s,k,an),-arb.pi()/2,arb.pi()/2) for k in range(2)])
    U=[[cycles[j][i] for j in range(2)] for i in range(2)]
    P=[[2*z.real for z in row] for row in U]
    Q=[[2*z.imag for z in row] for row in U]
    H=[[-(U[i][0]*U[j][1].conjugate()-U[i][1]*U[j][0].conjugate()).imag for j in range(2)] for i in range(2)]
    if H[0][0]<0:
        H=[[-v for v in row] for row in H]
    assert H[0][0]>0 and determinant(H)>0 and H[0][1].overlaps(H[1][0])
    assert (4*determinant(H)).overlaps(abs(determinant(P)*determinant(Q)))
    m2=[[2*h for h in row] for row in inverse(H)]

    a=(arb(4)/3).root(5)
    axis=[-4,-2,-1,1,a,2,4]
    # Integrate the positive real sheet on bounded intervals and its analytic
    # tails at both infinities. Endpoints are integration parameters too.
    terms=[]
    for k in range(2):
        left=quad(lambda s,an:(-1 if k else s)/rev(-s).sqrt(analytic=an),0,arb(1)/4)
        right=quad(lambda s,an:(1 if k else s)/rev(s).sqrt(analytic=an),0,arb(1)/4)
        blocks=[quad(lambda t,an:(t if k else 1)/f(t).sqrt(analytic=an),lo,hi) for lo,hi in zip(axis,axis[1:])]
        row=[left]+blocks+[right]
        assert all(z.imag.contains(0) for z in row)
        terms.append([z.real for z in row])
    logs=[]
    for block in [3,4,2,6,0]:
        logs.append([-2*sum(row[block:]) for row in terms])
    logs.append([-2*sum(row[:5]) for row in terms])
    def enc(m):
        return [[bound(x,digits) for x in row] for row in m]
    return {'denominator_power_of_ten':digits,'real_period_columns':enc(P),
            'imaginary_period_columns_divided_by_i':enc(Q),'inverse_real_period_matrix':enc(inverse(P)),
            'canonical_2theta_hermitian_matrix':enc(m2),'two_point_logs_rows':enc(logs)}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--digits',type=int,default=64)
    opts=parser.parse_args()
    if opts.digits<1:parser.error('digits must be positive')
    print(json.dumps(compute(opts.digits),indent=2))
