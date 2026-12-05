"""Certify bounds on the endpoint integral relaxation for any rational slope C>1.

For cell-constant symmetric kernels, the eigenvalue is the common cell length
times half the spectral radius of the binary adjacency matrix. All certificate
inequalities use integer arithmetic. Only the printed decimal bounds are rounded.
"""
import argparse
from fractions import Fraction


def neighbors(p, r, n, upper):
    """For each cell i, return the half-open forward range and diagonal flag."""
    out = []
    for i in range(n):
        if upper:
            first = p*i//(p-r)
            last = i + (n*r+p-1)//p
            diagonal = first <= i
        else:
            first = (p*(i+1)+p-r-1)//(p-r)
            last = i + n*r//p - 1
            diagonal = False
        lo = min(n, max(i+1, first))
        hi = max(lo, min(n, last+1))
        out.append((lo, hi, diagonal))
    return out


def apply(edges, v):
    """Multiply the symmetric adjacency by v using two range sums."""
    prefix = [0]
    for x in v:
        prefix.append(prefix[-1]+x)
    updates = [0]*len(prefix)
    out = []
    for (lo, hi, diag), x in zip(edges, v):
        updates[lo] += x
        updates[hi] -= x
        out.append(prefix[hi]-prefix[lo] + (x if diag else 0))
    active = 0
    for i in range(len(v)):
        active += updates[i]
        out[i] += active
    return out


def certificate(p, r, n, rounds):
    scale = Fraction(p, 2*r*n)
    estimates = []
    for upper in (False, True):
        edges = neighbors(p, r, n, upper)
        v = [1]*n
        damping = max(1, n*r//(3*p))
        for _ in range(rounds):
            a = apply(edges, v)
            v = [x*damping+y for x,y in zip(v, a)]
        a = apply(edges, v)
        if upper:
            num, den = 0, 1
            for ai,vi in zip(a,v):
                if ai*den > num*vi:
                    num,den=ai,vi
            bound = Fraction(num,den)
            assert all(ai*bound.denominator <= vi*bound.numerator for ai,vi in zip(a,v))
        else:
            bound = Fraction(sum(x*y for x,y in zip(v,a)),sum(x*x for x in v))
        estimates.append(scale*bound)
    assert 0 <= estimates[0] <= estimates[1]
    return estimates


def self_check():
    for p,r in ((11,10),(3,2),(2,1),(13,4),(9,1)):
        for n in range(2,20):
            for upper in (False,True):
                edges=neighbors(p,r,n,upper)
                v=[(i*i+3)%13+1 for i in range(n)]
                expected=[0]*n
                for i in range(n):
                    for j in range(i,n):
                        if upper:
                            active = p*i < (p-r)*(j+1) and p*(j-i-1)<n*r
                        else:
                            active = i<j and p*(i+1)<=(p-r)*j and p*(j+1-i)<=n*r
                        if active:
                            expected[i]+=v[j]
                            if j!=i:
                                expected[j]+=v[i]
                assert apply(edges,v)==expected


def double_slope_certificate():
    """Prove K v <= v/3 on [0,2] from a short rational linear spline."""
    knots=[1000,886,800,736,686,616,547,522,526,550,588,491,407,333,266,207,159,119,82,43,2]
    n=10
    def value(x):
        i=min(2*n-1, int(n*x))
        return (i+1-n*x)*knots[i]+(n*x-i)*knots[i+1]
    def integral(x):
        i=min(2*n-1, int(n*x))
        whole=Fraction(sum(knots[:i])+sum(knots[1:i+1]),2*n)
        return whole+(x-Fraction(i,n))*(knots[i]+value(x))/2
    def margin(x):
        kv=(integral(x/2)-integral(max(Fraction(0),x-1)))/2
        if x<=1:
            kv+=(integral(x+1)-integral(2*x))/2
        return value(x)/3-kv
    certificates=[]
    for i in range(4*n):
        a,b,c=(margin(Fraction(2*i+j,4*n)) for j in range(3))
        certificates.extend([a,2*b-(a+c)/2,c])
    assert len(certificates)==120 and min(certificates)==Fraction(23,480)
    return min(certificates)


def floor_units(x, units):
    return x.numerator*units//x.denominator


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slopes', nargs='*', default=['11/10','3/2','2','4','10','100'])
    parser.add_argument('--cells',type=int,default=8192)
    parser.add_argument('--rounds',type=int,default=96)
    args=parser.parse_args()
    if args.cells<1 or args.rounds<0: parser.error('positive cells and nonnegative rounds required')
    self_check()
    double_slope_certificate()
    for slope in args.slopes:
        c=Fraction(slope)
        if c<=1: parser.error('slopes must exceed one')
        lo,hi=certificate(c.numerator,c.denominator,args.cells,args.rounds)
        units=100000
        l=floor_units(lo,units)
        u=-floor_units(-hi,units)
        print(f'{c} {args.cells} {args.rounds} {l}/{units} {u}/{units}',flush=True)


if __name__=='__main__':
    main()
