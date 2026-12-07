# The decimal local factor for triangular digit-differences

For the normalized index-pair count C_k defined in [PAIR-DENSITY.md](PAIR-DENSITY.md), the limiting constant C satisfies

    1.176104254888 < C < 1.176104278721.

In particular C = 1.1761043 rounded to seven decimal places. This is an interval for the limiting constant, not an extrapolation from the values at finite precision.

## Separation of the two exceptional congruences

If 125 divides 8X+1, the first three digits of X, read as a padded integer, form one of 078, 203, 328, 453, 578, 703, 828, 953. The corresponding two-digit adjacent differences are 71, 23, 16, 12, 21, 73, 66, 42. None is 3 modulo 25, which is the unique singular value for 8Y+1 modulo 25. Thus on this input class Y has already stabilized at precision two. Outside this input class the input multiplicity has already stabilized at precision three.

For any k≥2 this gives the exact simplification

    C_k = E[R_3(X) R_k(Y)].

Indeed, on the exceptional input class the second factor is constant on each three-digit input cylinder, and the average of R_(k+1)(X) on that cylinder equals R_3(X). This follows by counting lifts of each square root, or by reducing the uniform index whose triangular image supplies the weights. Elsewhere the input weight already equals R_3(X). As a result the convergence estimate improves to O((3√5/10)^k): a singular output prefix admits at most three of ten choices for every next input digit while its maximal regular weight grows by √5 per digit on taking powers in pairs. The two valuations cannot both tend to infinity on a single digit stream.

## Reproducible finite count

Run `node pair_density.js 23` for the exact table. The independent verifier `python3 independent_collision.py` separately counts periodic pairs from the original triangular-index maps at small precision and propagates the singular states by aggregation. The full-precision bounds below use the first calculation.

After revealing digits d_0,…,d_k, every still-singular path carries input weight R_3(X), last digit a=d_k, and integer t=(8Y_low+1)/5^k. After a new digit b the scaled discriminant becomes t + 8·2^k·|a−b|. If it is divisible by 5, divide it by 5 and continue. Otherwise its exact valuation in the complete discriminant is k. An even k and unit 1 or 4 modulo 5 give multiplicity 2·5^(k/2), and all other regular exits give zero. The denominator at precision k is 10^(k+1), since k+1 input digits were chosen.

Write L_k for the limiting contribution of all paths regular by k. Let S_k be the *integer sum of input weights* on unresolved (k+1)-digit words, and P_k=S_k/10^(k+1). The still-singular contribution to C_k is 5^floor(k/2) P_k. For C, regular exits can be bounded by discarding their unit restriction. For even k the remaining contribution is at most

    2·5^(k/2) P_k ∑_{j≥0}(5·(3/10)²)^j = (40/11)·5^(k/2) P_k.

For odd k, first survive one additional digit at probability at most 3/10; the bound becomes (12/11)·5^((k+1)/2) P_k. The bounds apply at any finite precision without a conjecture about the distribution of future digits.

| k | C_k |
|---|---|
| 2 | 1.18 |
| 3 | 1.182 |
| 4 | 1.1755 |
| 8 | 1.17612125 |
| 12 | 1.17610401875 |
| 16 | 1.176104262203125 |
| 20 | 1.1761042592584765625 |
| 23 | 1.176104259257690625 |

At k=23 there are 89,481,964 unresolved units of input weight. The exact lower and upper numerators for C are 12,937,146,803,772,995,117,187,500 and 12,937,147,065,927,186,523,437,500 over the common denominator 11,000,000,000,000,000,000,000,000. The decimals above are rounded outwards.

## Other finite moduli

The preceding theorem and numerical certificate use only elementary decimal and modular arithmetic. Combining them with the [previous worker's fixed-modulus equidistribution theorem](https://github.com/tharunekam/math-work/blob/410f2f61b1d55d5233368857965051b9cc0f894c/research/math-fleet/workers/w125/distribution/DISTRIBUTION.md) gives a further consequence. For any fixed m coprime to 10 and k≥2, two independent unrestricted natural indices n,j satisfy

    D(T(n)) ≡ T(j)  mod m·10^k

with natural pair density C_k/(m·10^k). On each input progression modulo 2·10^(k+1) the low k difference digits are fixed for all sufficiently large n. On that progression the cited theorem gives uniform residues of D(T(n)) modulo m. Partition the output index by its residue modulo 2m·10^k. On each compatible pair of progressions the coprime congruence therefore contributes the factor 1/m, and summing recovers the formula. This is a statement about limits at fixed moduli. The root still requires equality of the actual integers.
