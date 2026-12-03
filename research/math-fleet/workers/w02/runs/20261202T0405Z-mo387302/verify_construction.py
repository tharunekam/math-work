"""Check the finite matrix identities used in the counterexample using NumPy/SciPy."""

import numpy as np
from scipy.linalg import cholesky, lu, norm, solve_triangular, toeplitz


def triangular_factors(matrix):
    permutation, lower, upper = lu(matrix)
    # The proof uses the unit-lower, upper factorization without row exchanges.
    if not np.array_equal(permutation, np.eye(len(matrix))):
        n = len(matrix)
        upper = matrix.copy()
        lower = np.eye(n)
        for j in range(n):
            lower[j + 1:, j] = upper[j + 1:, j] / upper[j, j]
            upper[j + 1:] -= lower[j + 1:, j, None] * upper[j]
            upper[j + 1:, j] = 0
    return lower, upper


def logarithmic_derivatives(matrix):
    lower, upper = triangular_factors(matrix)
    ident = np.eye(len(matrix))
    lower_inverse = solve_triangular(lower, ident, lower=True, unit_diagonal=True)
    upper_inverse = solve_triangular(upper, ident)
    middle = lower_inverse @ upper_inverse
    left = lower @ np.tril(middle, -1) @ lower_inverse
    right = upper_inverse @ np.triu(middle) @ upper
    return left, right


def main():
    a, r = 3 / 4, 5 / 4
    J = np.array([[0, 1], [-1, 0]])
    D = np.diag([1., -1.])
    K = np.eye(2) + a * J
    P = np.array([[3., -1.], [1., 3.]]) / np.sqrt(10)
    for n in (1, 2, 8, 32, 128):
        b = np.ones(n)
        for j in range(1, n):
            b[j] = b[j - 1] * (j - 1 + 0.25) / j
        B = toeplitz(b, np.r_[1., np.zeros(n - 1)])
        G = (B + B.T) / 2
        Tinv = cholesky(G, lower=True)
        T = solve_triangular(Tinv, np.eye(n), lower=True)
        H = r * (T @ B.T @ T.T - np.eye(n))
        A = a * np.kron(np.eye(n), J) + np.kron(H, D)
        M = np.eye(2 * n) + A
        L, U = logarithmic_derivatives(M)
        change = np.kron(np.eye(n), K @ P / r)
        cross = (change.T @ L @ change)[1::2, 0::2]
        expected = 6 / 25 * np.eye(n) + 87 / 200 * T @ B @ Tinv
        assert norm(cross - expected, 2) < 1e-10
        assert norm(A + A.T, 2) < 1e-10 and norm(A, 2) < 1
        assert norm(L @ M + M @ U - np.eye(2 * n), 2) < 1e-10
        print(f"N={n:3}  norm(A)={norm(A, 2):.6f}  norm(L)={norm(L, 2):.6f}  "
              f"cross-block residual={norm(cross - expected, 2):.2e}")


if __name__ == "__main__":
    main()
