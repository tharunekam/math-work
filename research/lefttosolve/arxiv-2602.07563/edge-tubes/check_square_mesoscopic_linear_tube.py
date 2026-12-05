"""Finite-square tube checks using fixed paths and reproducible unit exponentials.

Run with Python 3. The inequalities assessed here are pointwise estimates used
in the proof. Sampling these paths verifies arithmetic and indexing only.
"""
import cmath
import math
import random


def clog1p(z):
    if abs(z) > 1e-3:
        return cmath.log(1 + z)
    # Avoid cancellation at small tilt.
    out = 0j
    for power in range(12, 0, -1):
        out = ((-1) ** (power - 1) / power + out) * z
    return out


def one_minus_exp(z):
    if abs(z) > 1e-3:
        return 1 - cmath.exp(-z)
    return sum((-1) ** (j+1) * z**j / math.factorial(j) for j in range(1, 12))


def finite_integrals(k, t, arrivals):
    attenuation, total = 1+0j, 0j
    values = []
    for i, duration in enumerate(arrivals, 1):
        hazard = (k*i/t-1)/(k-i)
        integral = duration if hazard == 0 else one_minus_exp(hazard * duration) / hazard
        total += attenuation * integral
        attenuation *= cmath.exp(-hazard * duration)
        values.append(total)
    return values


def check(k, n, fraction, normalized_gap_scale, rng):
    x, delta = fraction*k, 1-fraction
    h = normalized_gap_scale * delta / math.sqrt(n)
    t, r = x*(1+1j*h), x*(1+h*h)
    assert 0 < x <= r < k
    amax = 1/delta
    arrivals = [rng.expovariate(1) for _ in range(k-1)]
    d = [(k-i)*x/(k*i-x) for i in range(1, n+1)]
    b = [x/(k*i-x) for i in range(1, n+1)]
    a = [1+bi for bi in b]
    theta = [1j*h*ai/(1-1j*h*bi) for ai, bi in zip(a,b)]
    v = [e/di for e, di in zip(arrivals, d)]
    weights = [1]*(n-1) + [k-n]
    last, q, survive = 1., [], []
    for vi in v:
        q.append(last * (-math.expm1(-vi)))
        last *= math.exp(-vi)
        survive.append(last)
    B, Ba, deltaB = [], [], []
    for i in range(n):
        B.append(math.fsum(d[l]*q[l] for l in range(i+1)))
        Ba.append(math.fsum(a[l]*d[l]*q[l] for l in range(i+1)))
        deltaB.append(sum(theta[l]*d[l]*q[l] for l in range(i+1)))
    U = math.fsum(di*vi for di,vi in zip(d,v)) - math.fsum(
        w*math.log1p(Bj/k) for w,Bj in zip(weights,B))
    V = math.fsum(ai*di*vi for ai,di,vi in zip(a,d,v)) - math.fsum(
        w*Aj/(k+Bj) for w,Aj,Bj in zip(weights,Ba,B))
    change = -sum(ti*di*vi for ti,di,vi in zip(theta,d,v)) + sum(
        w*clog1p(ch/(k+Bj)) for w,ch,Bj in zip(weights,deltaB,B))
    Ugrad, Vgrad = [], []
    for i in range(n):
        Di = [d[i]*survive[i] - (B[j]-B[i]) for j in range(i,n)]
        Ai = [a[i]*d[i]*survive[i] - (Ba[j]-Ba[i]) for j in range(i,n)]
        Ugrad.append(d[i] - math.fsum(weights[j]*Di[j-i]/(k+B[j]) for j in range(i,n)))
        Vgrad.append(a[i]*d[i] - math.fsum(weights[j]*(
            Ai[j-i]/(k+B[j])-Ba[j]*Di[j-i]/(k+B[j])**2) for j in range(i,n)))
    R = math.fsum(vi*Ui for vi,Ui in zip(v,Ugrad))
    assert min(Ugrad) > 0 and 0 < R <= 2*U + 1e-8
    gradient_ratio = max(abs(Vi)/(amax*Ui) for Vi,Ui in zip(Vgrad,Ugrad))
    assert gradient_ratio <= 3 + 1e-8
    remainder = abs(change+1j*h*V)/(amax**2*h**2*R)
    # |z|<1/2 gives |log(1+z)-z| <= |z|^2; the linear remainder costs one further unit.
    assert remainder < 2.00001
    jt = finite_integrals(k,t,arrivals)
    jr = finite_integrals(k,r,arrivals)
    assert abs(jt[n-1] - finite_integrals(k,t,arrivals[:n])[-1]) < 1e-11
    full = math.prod(1+z/k for z in jt)
    trunc = math.prod(1+jt[min(j,n-1)]/k for j in range(k-1))
    real = math.prod(1+z.real/k for z in jr)
    tail = 2*r/n * math.exp(-math.fsum(i*arrivals[i-1] for i in range(2,n+1))/(2*r))
    tail_ratio = abs(full-trunc)/(real*tail)
    assert tail_ratio <= 1.000001
    return R/U, gradient_ratio, remainder, tail_ratio


def main():
    rng = random.Random(260207563)
    rows = []
    for k in (48, 96, 160):
        for n in (5, 11, 19):
            for fraction in (.125, .55, .8, .95, .99, .999):
                for sign in (-1, 1):
                    for unused in range(6):
                        rows.append(check(k,n,fraction,sign*.19,rng))
    names = ('R/U','gradient/(A U_i)','|W|/(A^2 h^2 R)','physical transfer ratio')
    print(f'{len(rows)} cases, real x/k up to 0.999')
    for name, maximum in zip(names, map(max,zip(*rows))):
        print(f'{name}: {maximum:.8g}')


if __name__ == '__main__':
    main()
