# A rational cubic Sidon relaxation with conditional positive semidefiniteness

Date: 2026-12-04. Worker: w38. Exact research target: `Erdos30.erdos_30`.

**Status:** ordinary mathematical proof, independently reviewed at the displayed constants; not yet a Lean-checked theorem. This is a construction of fractional moments, not of Sidon sets. It does not prove or refute Erdős Problem 30.

The construction and argument were developed in the upper-bound lane and independently checked by the integrating worker. It extends the [w03 linear cubic barrier](https://github.com/tharunekam/math-work/blob/97fd1b808d68a5af97688e37bbe4b7c8a34f45d6/research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/upper/linear-third-moment-countermodel.md). That earlier result explicitly did not claim conditional positive semidefiniteness.

## 1. Statement and exact scope

For every integer t >= 64 divisible by 4, put

    K = 65536,
    r = K t,
    B = t r (r - 1/2),
    n = t B,
    k = t r,
    p = r/B.

These are integers except for the displayed rational p; B is divisible by 4. On I = {0,...,n-1}, there are rational moments y_S for all subsets S of size at most 3 such that:

1. y_empty = 1, y_{i} = p.
2. All Boolean atoms on at most three coordinates are nonnegative.
3. Sum_i y_{S union {i}} = k y_S for every |S| <= 2.
4. y_{i,j,l} = 0 for every ordinary arithmetic-progression triple.
5. With r_d = Sum_{i=0}^{n-d-1} X_i X_{i+d}, both L[X_z(1-r_d)] and L[(1-X_z)(1-r_d)] are nonnegative for every site z and positive ordinary difference d.
6. For every real affine polynomial f and every z, both L[X_z f^2] and L[(1-X_z) f^2] are nonnegative, with Boolean reduction understood.

Here L is the linear functional determined by the moments on Boolean-reduced polynomials of degree at most three. Moreover,

    (k - sqrt(n))/n^(1/4) -> 1/1024

as t tends to infinity through multiples of 4. Consequently the listed cubic constraints, including both conditional PSD families, cannot alone imply an upper error o(n^(1/4)).

No degree-four moments, degree-four collision identities, or pair-indexed PSD completion are asserted. The requirement r_d(r_d-1) = 0 for actual Sidon sets remains outside this relaxation.

## 2. Genuine random-block baseline

Uniformly shift a cyclic partition of I into t consecutive blocks of B sites. Independently select exactly r sites in every block. Let m_S be its genuine moments through degree three.

Set

    a = p(1-p)/(B-1),
    s(i,j) = min(|i-j|, n-|i-j|),
    K_ij = max(1-s(i,j)/B, 0),
    w_ij = p^2 - a K_ij  (i != j).

The probability that two distinct sites share a block is K_ij. Conditioning on the partition therefore gives m_i = p and m_ij = w_ij. In particular,

    w_ij >= p^2/2,
    Sum_{j != i} w_ij = (k-1)p,
    np = k.

For any three distinct sites, each partition produces a product of falling-factorial inclusion probabilities. Since r >= 4,

    p^3/4 <= m_{i,j,l} <= p^3.

For example, the smallest ratio to p^3 is bounded below by
(1-1/r)(1-2/r) >= 3/8, and the factors involving B only increase this lower bound. Selecting additional distinct sites in a fixed block has conditional probability at most p.

All moments are rational because this is a finite uniform experiment. The number of selected sites is identically k.

## 3. Uniform ordinary-difference capacity slack

Write w_d for the pair moment at ordinary distance d and put R_d = (n-d)w_d. Set

    R_0 = n(p^2-a) = t r(r-1)/(B-1),
    q = 1-R_0 = (tr/2-1)/(B-1).

For 1 <= d <= B, direct expansion gives

    R_d = R_0 + [ta-(p^2-a)]d - ad^2/B,

where

    ta-(p^2-a) = r[B(t-r+1)-tr] / [B^2(B-1)] <= 0.

For every d >= B, including the wraparound range,

    R_d <= (n-B)p^2 <= R_0.

The latter inequality is equivalent to (t-r)B <= (t-1)r and follows from r >= t. Thus every positive ordinary difference satisfies

    R_d <= 1-q,
    q >= tp/4 >= 16p.

For the middle inequality, clear positive denominators: it becomes
(tr-4)B+tr >= 0. Also p <= 1/4. This intentionally leaves capacity slack before repairing the arithmetic progressions.

## 4. Exact pair-consistent removal of AP triples

For a symmetric edge array b, put s_i = Sum_{j != i} b_ij and S = Sum_{i<j} b_ij. Define the triangle array

    (Rb)_ijl =
      (b_ij+b_il+b_jl)/(n-4)
      - (s_i+s_j+s_l)/[(n-4)(n-3)]
      + 2S/[(n-4)(n-3)(n-2)].

Let (Ly)_ij = Sum_{z not in {i,j}} y_ijz. Direct summation gives LR = Id.

Let F be the ordinary AP triples, and P_F the projection onto these coordinates. For u supported on F,

    ||RLu||_infinity <= 18 ||u||_infinity/(n-4).

Indeed a pair has at most three AP completions; a vertex belongs to at most n-1 AP triples; and |F| <= n(n-1)/4. The resulting coefficient, after factoring 1/(n-4), is

    9 + 6(n-1)/(n-3) + 3n(n-1)/[2(n-3)(n-2)] <= 18

for n >= 40. The rational terms decrease with n, so checking n=40 suffices.

Set Q = P_F R L P_F. Its sup norm is less than 1, so I-Q is invertible. Define

    u = (I-Q)^(-1) P_F m_3,
    Delta = -u + RLu,
    y_3 = m_3 + Delta.

All operators are finite rational matrices. Invertibility over the reals implies the inverse matrix has rational entries. The Neumann-series norm estimate gives

    ||u||_infinity <= 2p^3,
    ||RLu||_infinity <= 36p^3/(n-4).

The identities LR=Id and (I-Q)u=P_F m_3 give

    L Delta = 0,
    P_F y_3 = 0.

Keep all lower moments unchanged. Thus the fixed-cardinality identities survive. Outside F,

    p^3/4 - 36p^3/(n-4) <= y_T <= 2p^3,

and the lower bound is positive for the present parameters. On F, y_T=0.

Every three-coordinate Boolean atom is nonnegative. Lower bounds for atom types 111, 110, 100, 000 are respectively

    0,
    p^2/2 - 2p^3,
    p - 2p^2,
    1 - 3p - 2p^3.

These are nonnegative for p <= 1/4. Marginalizing supplies the same conclusion on fewer coordinates.

## 5. Conditional linear capacities

For the genuine baseline, if z is not an endpoint of the distance-d pair,

    m_{z,i,i+d} <= p w_d.

This holds for each partition separately, because adding z to a prescribed set in its block has conditional inclusion probability at most p, and hence remains true after averaging partitions. The at most two endpoint terms give

    ell_z(d;m) := E[X_z r_d] <= p R_d + 2p^2.

For fixed z,d at most three triples in this row are AP triples. The repair changes the row by at most

    6p^3 + 36n p^3/(n-4) <= 46p^3,

using n >= 40. Hence

    ell_z(d;y) <= p(1-q)+2p^2+46p^3 <= p,

because q >= 16p and p <= 1/4. The complementary localizer obeys

    L[(1-X_z)(1-r_d)]
      = 1-p-R_d+ell_z(d;y)
      >= q-p >= 0,

since all terms in ell_z(d;y) are nonnegative.

## 6. An elementary graph spectral gap

For a real vector v on I, define

    E(v) = Sum_{i<j} K_ij (v_i-v_j)^2.

Partition the cycle into m=4t consecutive chunks of length H=B/4, and let mu_b be the mean of v on chunk b. Pairs between adjacent chunks have K_ij >= 1/2.

For two adjacent chunks, the exact cross-pair identity is

    Sum_{i in C_b, j in C_(b+1)} (v_i-v_j)^2
      = H Sum_{i in C_b}(v_i-mu_b)^2
        + H Sum_{j in C_(b+1)}(v_j-mu_(b+1))^2
        + H^2(mu_b-mu_(b+1))^2.

Summing only adjacent-chunk contributions already proves

    E(v) >= H Sum_i(v_i-mu_block(i))^2
              + (H^2/2) Sum_b(mu_b-mu_(b+1))^2.

This coefficient H comes from the two adjacent chunks incident to each chunk; it does not require assigning weight 1 to pairs within a chunk.

If Sum_i v_i=0, then Sum_b mu_b=0. Writing
mu_b = (1/m) Sum_c(mu_b-mu_c), and then applying Cauchy-Schwarz along cyclic paths of at most m edges, gives the loose but sufficient bound

    Sum_b mu_b^2 <= m^2 Sum_b(mu_b-mu_(b+1))^2.

Variance decomposition now yields

    E(v) >= B/(128t^2) Sum_i v_i^2.

Delete a site z. For v_z=0 and Sum_{i != z}v_i=0,

    E_{-z}(v)
      = E(v) - Sum_{i != z} K_zi v_i^2
      >= [B/(128t^2)-1] Sum_i v_i^2
      >= B/(256t^2) Sum_i v_i^2,

because 0 <= K_zi <= 1 and B >= 256t^2.

## 7. A gap for both genuine conditional covariance matrices

Condition on X_z=b, where b is 0 or 1. The partition shift remains uniform: the probability of either event is independent of the shift.

For a block not containing z, the sampling variance coefficient multiplying Sum_{i<j}(v_i-v_j)^2 is

    a = r(B-r)/[B^2(B-1)].

In the block containing z, with z removed, the coefficients are

    gamma_1 = (r-1)(B-r)/[(B-1)^2(B-2)],
    gamma_0 = r(B-r-1)/[(B-1)^2(B-2)].

Both are at least a/2. For gamma_1 this follows from (r-1)/r >= 1/2; for gamma_0 it follows from (B-r-1)/(B-r) >= 1/2; the remaining ratio B^2/[(B-1)(B-2)] exceeds 1.

The law of total variance and the uniform shift therefore give, for the mean-zero vector on I minus z,

    Var(Sum_{i != z} v_i X_i | X_z=b)
      >= (a/2) E_{-z}(v)
      >= aB/(512t^2) ||v||_2^2.

For either b, its probability is at least p; also aB >= p/2. Consequently, for every affine f whose variable coefficients sum to zero outside z,

    E[s_b f^2] >= p^2/(1024t^2) ||v||_2^2,

where s_1=X_z and s_0=1-X_z. A constant term cannot decrease this estimate, because the second moment is at least the variance.

## 8. The repair preserves conditional PSD

Modulo X_z=b and Z:=Sum_i X_i=k, an arbitrary affine polynomial can be represented as

    f = c + Sum_{i != z} v_i X_i,
    Sum_{i != z} v_i = 0.

The repaired functional respects this replacement in L[s_b f^2]. Multiples of s_b(X_z-b) vanish after Boolean reduction. The other change is a multiple of Z-k by a polynomial of degree at most two, and all the corresponding fixed-cardinality identities hold.

For such a representation, the repair changes only the off-diagonal quadratic matrix:

    D^(z)_ij = Delta_{zij}  (i != j, i,j != z),
    D^(z)_ii = 0.

In a row of u^(z), at most three entries can be AP triples. Its absolute row sum is at most 6p^3. The RLu part has absolute row sum at most

    36(n-2)p^3/(n-4) <= 38p^3.

Thus every absolute row sum of the symmetric matrix D^(z) is at most 44p^3. Using 2|v_i v_j| <= v_i^2+v_j^2 and symmetry gives

    |v^T D^(z) v| <= 44p^3 ||v||_2^2.

For complementary conditioning the perturbation changes sign, with the same bound. Finally,

    1/(1024pt^2) = [K-1/(2t)]/1024 > 63.

Subtracting the repair bound from the genuine gap leaves at least

    19p^3 ||v||_2^2 >= 0

for both conditional quadratic forms. The affine constant and the site/cardinality kernel directions have already been handled, so this proves the full stated conditional PSD families.

## 9. Surplus and consequence for the research program

Here

    n = K^2 t^4 - (K/2)t^3,
    k = Kt^2,
    k^2-n = (K/2)t^3.

Rationalizing k-sqrt(n), then dividing by n^(1/4), gives

    (k-sqrt(n))/n^(1/4) -> 1/(4sqrt(K)) = 1/1024.

This is an infinite family at a positive fourth-root surplus. It rules out closing the exact Erdős upper-error problem from these cubic constraints alone. It says nothing about the existence of actual Sidon sets with this surplus.

The next upper-bound work must add genuinely stronger information, such as exact degree-four collision constraints and their global PSD compatibility, or an argument outside this relaxation. The all-N lower-bound construction remains a separate open obligation.
