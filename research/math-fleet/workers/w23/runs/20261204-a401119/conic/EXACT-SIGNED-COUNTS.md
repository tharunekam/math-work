# Exact trace-zero conic counts in characteristic two

Status: mathematical derivation, independent of any compiler receipt. This is an exact formula at every positive extension degree. It does not solve A401119; it explains a small-degree obstruction boundary in the norm-slice family.

Let q=2^m, let T be the absolute trace to F2, let chi(x)=(-1)^T(x), and let N_m be the number of ordered pairs u,v in F_q satisfying u²+uv+v²=1 and T(u)=T(v)=0. The conic character identity developed in the independent helper pipeline (packet 88, pending its own compiler checks) is

    4 N_m = 2^m - s_m + 3 s_m K_m,    s_m=(-1)^m,
    K_m = sum over x in F_q^* of (-1)^T(x+x^-1).

Carlitz, “Kloosterman sums and finite field extensions”, Acta Arithmetica 16 (1969), 179–193, Theorem 1 (4.12), recurrence (5.7) and specialization (6.8): https://matwbn.icm.edu.pl/ksiazki/aa/aa16/aa1625.pdf . The following specializes his argument to F2 without analytic convergence or elliptic geometry.

## Signed monic binary polynomials

For a monic f in F2[X] with constant term 1, define epsilon(f) as (-1) to the bit nextCoeff(f)+coeff_1(f), where nextCoeff(1)=0. The constant polynomial 1 has weight +1. The coefficient of X in a product is the sum of the corresponding two coefficients; for monics, nextCoeff is also additive under multiplication. Thus epsilon is multiplicative. For d=1 the sole polynomial X+1 has weight +1. For d=2 the coefficients being added coincide, so both polynomials have weight +1. For d>=3, f -> f+X is an involution preserving monicity, degree and constant term, and negating epsilon; it pairs the terms. Thus the degree generating series of these signed weights is exactly A(T)=1+T+2T².

## Closed points and the missing global finite-field specialization

Unique monic factorization gives A(T)=product over monic irreducibles P != X of (1-epsilon(P) T^deg(P))^-1, coefficientwise (only finitely many factors matter at a chosen order). Take TD/dT log on both sides; formal series have constant term 1. For n>=1 the resulting coefficient on the product side is the sum over irreducible P of degree r dividing n of r*epsilon(P)^(n/r). Such a P contributes exactly r distinct conjugate roots in F_{2^n}. For any one root alpha, the sum of the conjugates of alpha in F_{2^r} is nextCoeff(P) and the sum of the inverse conjugates is coeff_1(P) (constant term 1, characteristic 2). In degree n these field traces are repeated n/r times, so every root contributes epsilon(P)^(n/r). Every nonzero field element occurs in one such root set; consequently the coefficient is the *actual* K_n, not a count in an unrelated model.

One can avoid all formal infinite products: sum n*epsilon(f) over degree-n monics f with constant 1; write n as the sum over P and j>=1 with P^j|f of deg(P). Cancel P^j and factor the weight. If A_i is the signed polynomial coefficient, this proves n*A_n=sum_{r=1}^n K_r*A_{n-r}, equivalent to the logarithmic derivative and finite in Lean.

Hence sum_{n>=1} K_n T^n = (T+4T²)/(1+T+2T²). Equivalently K_0=-2 (recurrence convention, not field of order 1), K_1=1 and K_{m+2}=-K_{m+1}-2K_m. This proves the stated N_m by integer recursion. The auxiliary roots of x²+x+2 have complex absolute value sqrt(2), whence |K_m|<=2*sqrt(2^m); no such bound is needed to compute any exact N_m.

## Boundary values and consequences

| m | K_m | N_m |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 3 | 3 |
| 3 | -5 | 6 |
| 4 | -1 | 3 |
| 5 | 11 | 0 |
| 6 | -9 | 9 |
| 7 | -13 | 42 |
| 8 | 31 | 87 |
| 9 | -5 | 132 |
| 10 | -57 | 213 |
| 11 | 67 | 462 |
| 12 | 47 | 1059 |

Thus m>=7 is exactly the threshold for N_m>=10, after combining the finite cases with the already derived uniform estimate for m>=9. The case m=6 is sharp: 2^6+9=73 equals the Bracken–Leander exponent 2^6+2^3+1 on dimension 12. The nine conic pairs cannot create the hoped-for eight-point fiber there. Merely checking the integer recurrence does not establish its finite-field identification in Lean; these layers must retain separate statuses until checked.
