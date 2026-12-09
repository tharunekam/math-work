"""Check specific exact examples in three independent recurrence representations."""
from math import ceil, factorial

from sympy.polys.domains import QQ, QQ_I


def real(q):
    return QQ_I(q, 0)


def norm_squared(z):
    return z.x*z.x + z.y*z.y


def run(k, n, u):
    ratio = QQ(n, n-k)
    m = int(ceil(24*ratio*k*k))
    z = real(QQ(m*n, k)) * u
    xs = [None]
    scales = [None]
    grouped = [[QQ_I.one]]
    old_l = [QQ_I.one]
    reference = QQ_I.one
    early_end = 0
    eps_squared = norm_squared(1-u)
    far = eps_squared >= QQ(1, 64) / ratio**2
    for i in range(1, k+1):
        scale = QQ(n*i, k*(n-k+i))
        scales.append(scale)
        xi = 1-real(scale)*u
        xs.append(xi)
        reference *= real(QQ(m-i, m)) / xi
        early = not far and (1-scale)**2 >= 4*eps_squared
        if early:
            early_end = i
        prev = grouped[-1]
        row = [QQ_I.one]
        for d in range(1, i+1):
            mult = real(1-QQ(d, i))*xi + real(QQ(d, i)*(1-QQ(i, m)))
            prior = prev[d] if d < i else QQ_I.zero
            row.append((xi*prior+real(QQ(i-d+1, m))*row[-1])/mult)
            if early:
                bound = QQ(2*k*k, m)**d / factorial(d)
                assert norm_squared(row[-1]) <= bound**2
        grouped.append(row)
        ell = []
        tau = z / real(n-k+i)
        for j in range(i+1):
            prev_same = old_l[j] if j < i else QQ_I.zero
            prev_lower = old_l[j-1] if j else QQ_I.zero
            current_lower = ell[j-1] if j else QQ_I.zero
            num = prev_same + (m-j)*prev_lower + (m-j)*(i-j+1)*tau*current_lower
            ell.append(num/(m-j-(i-j)*tau))
        old_l = ell
    assert old_l[-1] == reference * sum(grouped[-1])
    for d in range(1, k+1):
        assert norm_squared(grouped[-1][d]) <= (12*ratio*k*k/m)**(2*d)

    # For the near region, continue each previously grouped endpoint directly
    # via its individual feasible event paths. Sum first, then compare exactly.
    if not far:
        terms = grouped[early_end]
        for j in range(early_end+1, k+1):
            assert 4*j > 3*k
            updated = [QQ_I.zero]*(j+1)
            def hold(e):
                b = scales[j]*QQ(m*(j-e), j*(m-e))
                return QQ_I.one/(1-real(b)*u)
            for d0, subtotal in enumerate(terms):
                path = subtotal*xs[j]*hold(d0)
                for d in range(d0,j+1):
                    updated[d] += path*real(QQ(m,m-d))
                    if d < j:
                        path *= real(QQ(j-d,m-d))*hold(d+1)
            terms = updated
        assert terms == grouped[-1]
    return far, early_end


assert QQ(256,23) < 12
assert QQ(5,3)*(QQ(47,23)+(QQ(8,3)+QQ(48,47))*QQ(24,23)) < 12
far_count = near_count = total = 0
near_patterns = set()
for k in (2, 3, 5, 8, 11):
    for n in (k+1, 2*k, 4*k):
        ratio = QQ(n, n-k)
        tangent = QQ(1, 10)/ratio
        points = (real(-QQ(2,3)), QQ_I(QQ(1,4), QQ(3,5)),
                  real(1-QQ(1,8)/ratio), real(1-QQ(1,9)/ratio),
                  QQ_I(1-tangent**2, tangent), real(1-QQ(1,1000)/ratio))
        for u in points:
            far, early = run(k,n,u)
            total += 1
            if far:
                far_count += 1
            else:
                near_count += 1
                near_patterns.add((k, k-early))
print("exact recurrence comparisons:", total)
print("far and near cases:", far_count, near_count)
print("near cases (matching size, late-stage count):", sorted(near_patterns))
