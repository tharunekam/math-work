"""Exact tests for the finite variance sandwich and rectangular sparse coefficients."""
from fractions import Fraction as F
from math import perm

from check_published_moments import physical_moments, bounds


def collision_moments(m, n, k):
    N = m * n
    h = F(N, k)
    p = 1 - F(perm(m, k) * perm(n, k), perm(N, k))
    means = [h * F(max(j - 2, 0), N - j + 1) for j in range(1, k + 1)]
    means += [h * F(k - a, (m - a) * (n - a)) for a in range(1, k)]
    return p, sum(means)**2 + sum(w*w for w in means)


def published_coefficients(k):
    # Differentiate the exact rectangular first/second-moment sums at
    # x=1/m=0, y=1/n=0, before dividing by their respective k and k².
    cells = [(i, j) for i in range(k) for j in range(k-i)]
    mean0 = F(len(cells), k)
    mx, my = (F(sum(c[d] for c in cells), k) for d in (0, 1))
    sx = sy = second0 = 0
    for i, j in cells:
        for u, v in cells:
            if i > u:
                continue
            multiplicity = int(v <= j) + int(j <= v and u+v < k-1)
            second0 += multiplicity
            sx += multiplicity * (i+u)
            sy += multiplicity * (j+v)
    variance0 = F(2*second0, k*k) - mean0**2
    return (mean0, variance0, mx, my,
            F(2*sx, k*k) - 2*mean0*mx, F(2*sy, k*k) - 2*mean0*my)


def main():
    boards = 0
    for m in range(1, 16):
        for n in range(1, 17):
            for k in range(1, min(m, n)+1):
                variance = physical_moments(m, n, k)[2]
                V = bounds(m, n, k)[0]
                p, D = collision_moments(m, n, k)
                excess = variance - V
                assert excess >= 0
                # Squaring only a positive remainder gives an exact test of
                # excess <= p*(D + 2 sqrt(V D)) without floating arithmetic.
                remainder = excess - p*D
                assert remainder <= 0 or remainder**2 <= 4*p*p*V*D
                boards += 1
    for k in range(1, 33):
        mean0, variance0, mx, my, vx, vy = published_coefficients(k)
        c = F(k*k-1, 6)
        assert mean0 == F(k+1, 2) and variance0 == F((k+1)*(2*k+1), 6*k)
        assert mx == my == vx == vy == c
        assert F(sum((k-b)*b for b in range(1,k)), k) == c
        assert F(2*sum((k-b)*b*b for b in range(1,k)), k*k) == c
    print(f"Exact finite variance lower and upper bounds passed on {boards} feasible rectangles.")
    print("For every k=1..32, direct exact differentiation of Wästlund's moment sums")
    print("gave both mean and variance coefficients (k²−1)/6 in each of 1/m and 1/n.")
    for m,n,k in [(32,512,4), (512,32,4), (4096,4096,4), (65536,8192,6)]:
        mean, _, variance = physical_moments(m,n,k)
        lam = F(1,m) + F(1,n)
        v0 = F((k+1)*(2*k+1), 6*k)
        mean_slope = (F(m*n,k)*mean - F(k+1,2))/lam
        variance_slope = (variance-v0)/lam
        print(f"{m}x{n} rank {k}: mean slope {float(mean_slope):.9f}, "
              f"variance slope {float(variance_slope):.9f}, limit {F(k*k-1,6)}")


if __name__ == "__main__":
    main()
