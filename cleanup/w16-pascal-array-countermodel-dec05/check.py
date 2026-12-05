"""Finite replay of the written Pascal-array countermodel; not a Lean check."""
from math import comb


def f(n):
    assert n >= 1
    N = 1
    while 4 * N <= n:
        N *= 4
    return 2 * (N - 1) // 3 + min(n - N, N) + max(n - 2 * N, 0) // 2


def source(k, l):
    # A surrogate symmetric Pascal source, not claimed to be actual Ramsey.
    return comb(k + l - 2, k - 1)


def U(k, l, M):
    return max((k-1)*(l-1)+1, source(min(k, M), l),
               source(k, min(l, M)), 2**f(max(1, min(k, l)-M+1)))


def main():
    checked = 0
    for M in (2, 4, 9):
        for k in range(1, 129):
            for l in range(1, 129):
                u = U(k, l, M)
                assert (k-1)*(l-1)+1 <= u <= source(k, l)
                assert u == U(l, k, M)
                if min(k, l) <= M:
                    assert u == source(k, l)
                if k > 1:
                    assert U(k-1, l, M) <= u
                if l > 1:
                    assert U(k, l-1, M) <= u
                if k > 1 and l > 1:
                    assert u <= U(k-1, l, M) + U(k, l-1, M)
                checked += 1
    for n in range(1, 262144):
        assert 0 <= f(n+1)-f(n) <= 1
    for j in range(10):
        N = 4**j
        assert 3*f(N) == 2*(N-1)
        assert 3*f(2*N) == 5*N-2
    # Independently test that the exponential term eventually dominates both
    # diagonal and a concrete sublinear off-diagonal mesh.
    meshes = 0
    for M in (2, 4, 9):
        for n in range(256, 1025):
            s = int(n**0.5)
            k = n-s
            assert U(n, n, M) == 2**f(n-M+1)
            assert U(k, n, M) == 2**f(k-M+1)
            assert U(n, n, M) <= 2**s * U(k, n, M)
            meshes += 1
    print(f"{checked} bivariate entries, 262143 increment checks, "
          f"20 endpoint identities, {meshes} mesh checks: PASS")


if __name__ == '__main__':
    main()
