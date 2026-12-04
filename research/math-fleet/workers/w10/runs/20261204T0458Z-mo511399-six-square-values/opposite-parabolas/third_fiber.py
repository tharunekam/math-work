"""Recover both shared roots from the third quadratic through the four other marks."""
from complete import D0, F, coefficients, factors, isqrt, prod
from collections import Counter
import hashlib
import json


def partitions(four):
    for i in range(1, 4):
        left = four[0], four[i]
        right = tuple(x for x in four if x not in left)
        yield left, right


def rational_sqrt(x):
    if x < 0:
        return None
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    return F(n, d) if n*n == x.numerator and d*d == x.denominator else None


def known_quadratic(four, q, abc):
    n0, u0, w = q
    marks = []
    for first, second in partitions(four):
        t, u = first
        m, n = second
        total = F(t+u+m+n-2*u0/w, 4)
        product = F(t*u+m*n+2*n0/w, 4)
        d = total*total - 4*product
        z = rational_sqrt(d)
        roots = [] if z is None else [(total-z)/2, (total+z)/2]
        positive = [int(x) for x in roots if x.denominator == 1 and x > 0 and x not in four]
        for x in [0,1,-1,2,*four,*roots]:
            g1, g2 = (x-t)*(x-u), (x-m)*(x-n)
            q3 = n0+u0*x+w*x*x
            fx = prod(1+c*x for c in abc)
            g0 = x*x-total*x+product
            assert q3*q3-fx == w*w*g1*g2
            assert (q3+w*g1)**2-fx == 4*w*w*g0*g1
            assert (q3+w*g2)**2-fx == 4*w*w*g0*g2
        for x in positive:
            y = prod(1+c*x for c in abc)
            assert rational_sqrt(F(y)) is not None
        marks.append(dict(first=first,second=second,shared_sum=str(total),shared_product=str(product),
                          discr=str(d),rational_roots=list(map(str,roots)),new_positive_integer_x=positive))
    return marks


def all_curvatures(four):
    # Fix four unshared marks. D=(4R-P-Q)^2-4PQ. The positive rational
    # curvature requires D to be a nonzero integer square. Both factors
    # have even parity since their product is divisible by four.
    stats=Counter()
    integral=[]
    for first, second in partitions(four):
        P,Q=prod(first),prod(second)
        for h,k in factors(P*Q):
            delta=k-h
            den=delta*delta
            for sign in (-1,1):
                R4=P+Q+sign*(h+k)
                if R4<=0 or R4%4: continue
                R=R4//4
                assert (4*R-P-Q)**2-4*P*Q==den
                stats['positive_integral_R']+=1
                # r+s >= ceil(sqrt(4R)) and C >= 6 on target.
                low=isqrt(4*R)
                if low*low != 4*R:low+=1
                if 3*den>4*(sum(four)-2*low):continue
                stats['R_can_reach_C_six']+=1
                for r,s in factors(R):
                    if len(set(four)|{r,s})<6:continue
                    stats['disjoint_completions']+=1
                    A,B,C,D=coefficients((r,s),first,second)
                    assert D==den
                    if A<6*D or B<11*D or C<6*D or any(x%D for x in (A,B,C)):continue
                    A,B,C=(x//D for x in (A,B,C))
                    disc=A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
                    slopes=[]
                    if disc>0 and isqrt(disc)**2==disc:
                        for a,bcp in [(x,C//x) for x in range(1,min(isqrt(C)+1,A//3)+1) if C%x==0]:
                            if ((a-A)*a+B)*a!=C:continue
                            e=(A-a)**2-4*bcp
                            if e>0 and isqrt(e)**2==e:
                                b=(A-a-isqrt(e))//2;c=A-a-b
                                if a<b<c and a*b*c==C and a*b+a*c+b*c==B:
                                    slopes.append([a,b,c])
                                    assert all(isqrt(prod(1+y*x for y in (a,b,c)))**2==prod(1+y*x for y in (a,b,c)) for x in (*four,r,s))
                    integral.append(dict(shared=[r,s],first=first,second=second,A=A,B=B,C=C,disc=disc,integer_splits=slopes))
    return dict(counts=dict(stats),integral_models=integral)


def main():
    src=D0.parent/'paired-parabolas-controls/free-intercept-fibers.json'
    out=[]
    for row in json.loads(src.read_text())['fibers']:
        q=tuple(F(row[k]) for k in ('n','u','v'))
        xs=tuple(row['x'])
        out.append(dict(abc=row['abc'],unshared=xs,third_quadratic=list(map(str,q)),
                        same_model=known_quadratic(xs,q,row['abc']),arbitrary_model=all_curvatures(xs)))
    # Reverse both positive-mark controls from oracle.py using Q3.
    controls=[]
    for sh,p1,p2,co in [((7,11),(14,9),(5,8),(F(1),F(1),F(0))),
                         ((48,15),(24,99),(8,3),(F(1,6),F(1,6),F(1)))]:
        r,s=sh;t,u=p1;m,n=p2
        A,B,C,D=coefficients(sh,p1,p2)
        v=F(4,isqrt(D));w=v/2
        n0=v*(r*s+F(t*u-m*n,4))-w*t*u
        u0=v*(-r-s+F(m+n-t-u,4))+w*(t+u)
        case=known_quadratic(p1+p2,(n0,u0,w),co)[0]
        assert sorted(case['new_positive_integer_x'])==sorted(sh)
        controls.append(dict(third_quadratic=list(map(str,(n0,u0,w))),recovered_shared=case['new_positive_integer_x']))
    s=dict(source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),cases=out,positive_controls=controls)
    (D0/'third-fibers.json').write_text(json.dumps(s,indent=2)+'\n')
    print('rational shared solutions',[(i,j,z['rational_roots'])for i,row in enumerate(out) for j,z in enumerate(row['same_model']) if z['rational_roots']])
    print('integral cubic candidates',sum(len(row['arbitrary_model']['integral_models'])for row in out))
    print('positive slope triples',[(row['abc'],hit)for row in out for hit in row['arbitrary_model']['integral_models'] if hit['integer_splits']])
    print('positive controls',controls)
if __name__=='__main__':
    main()
