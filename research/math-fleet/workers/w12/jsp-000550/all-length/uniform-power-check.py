from fractions import Fraction as Q
from math import factorial
import json


def recurrence(k, d):
    roots = list(range(1-k, k, 2))
    S = [sum(j**i for j in roots) for i in range(2*d+1)]
    c = [1]
    for i in range(1, 2*d+1):
        c.append(sum((-1)**(l-1)*d*S[l]*c[i-l]
                     * (factorial(i-1)//factorial(i-l))*k**(l-1)
                     for l in range(1, i+1)))
    return [Q(v, factorial(i)*k**i) for i,v in enumerate(c)]


def product_series(k,d):
    # Independent direct binomial convolution in t^2, including zero offset.
    out=[Q(1)]+[Q(0)]*d
    for j in range(1 if k%2==0 else 2, k, 2):
        b=[Q(1)]
        for i in range(1,d+1):
            b.append(b[-1]*(Q(d,k)-(i-1))*(-j*j)/i)
        out=[sum(out[h]*b[i-h] for h in range(i+1)) for i in range(d+1)]
    return [out[i//2] if i%2==0 else Q(0) for i in range(2*d+1)]


def evaluate_poly(c,d,z):
    v=Q(0)
    for a in c[:d+1]:
        v=v*z+a
    return v


def main():
    cases=coefficients=moment_controls=integer_caps=0
    indices={}
    for k in range(2,61):
        for d in range(1,k//2+1):
            if k%d: continue
            c=recurrence(k,d)
            assert c==product_series(k,d)
            coefficients+=len(c)
            D=factorial(2*d)*k**(2*d)
            assert all((a*D).denominator==1 for a in c)
            j0=next(i for i in range(d+1,2*d+1) if c[i])
            indices[str(j0-d)]=indices.get(str(j0-d),0)+1
            assert abs(c[j0])*D>=1
            assert sum(evaluate_poly(c,d,z)**2 for z in range(1-k,k,2))>0
            moment_controls+=1
            B=8*D*2**d*(2*k)**(2*d+1)
            assert B>4*k
            assert B>6*D*Q(3,2)**d*(2*k)**(2*d+1)
            assert B>4*D*Q(3,2)**d*k**d*(2*k)**(d+1)
            assert k*B//2< (4*k)**(6*d+2) <= (4*k)**(3*k+2)
            integer_caps+=1
            cases+=1
    print(json.dumps(dict(lengths='2..60',divisor_cases=cases,coefficients_compared=coefficients,moment_controls=moment_controls,integer_caps=integer_caps,first_nonzero_index_minus_degree=indices),sort_keys=True,indent=2))

if __name__=='__main__': main()
