# MO 121687: exact quadratic coefficients and strict coordinate monotonicity

2026-12-05. W66 source-fidelity/ mathematical supplement to the already completed W09 proof, not a fresh target claim or a replacement submission. Existing credit and authorship are preserved.

## Statement and evidence

- Original: https://mathoverflow.net/questions/121687/multivariate-polynomial-with-positive-coefficients (February 13, 2013), parts (1) and (2); crosspost https://math.stackexchange.com/questions/292922/multivariate-polynomial-with-all-coefficients-positive.
- Registered statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-121687.lean (observed blob 02d87847b946ca29d76e209a5e2dbc47a0b9c3a7). The Lean expression places a rational factor 1/2 in EACH factor of the product, as the original source does; the informal header can be read ambiguously but the code is faithful. The index k : Fin n corresponds to k+1 in the original and the erase k product excludes the correct variable. The registered statement proves part (2) for all n >= 3. Rational coefficients are exact and also give real polynomial coefficients by the canonical embedding.
- Existing accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-121687.lean (observed canonical blob 6bb7af4318c4aa56e67250c4e80486bcceb6f5c4). W09's original credited proof is recorded in the completed operations entry and https://github.com/tharunekam/math-work/blob/5c9a2b2e5bde2038bbdea8a186fcbcf7ea03640e/verification/oma-publication/landing-followthrough-20261204.json. The existing canonical source credits @UlteriorAI for the subset expansion and dimension-three reduction and @MMexicann for the exponent levels. Archive byte comparison this run was rate-limited; no new checker acceptance or independent-review credential claimed.
- Public site https://lefttosolve.com/p/mo-121687 records 45 points for @tharunekam, proof accepted / statement being verified. Both original posts were read; no comprehensive novelty conclusion is asserted. The proof author account is ineligible to supply independent community confirmation.

## Exact additional mathematical conclusion

Write m=2n-2, D=nm, x_i=y_1+...+y_i, and let g be exactly the original polynomial. Set u_i=sum_{j=2}^i y_j (u_1=0), so x_i=y_1+u_i. The part of g of total degree two in y_2,...,y_n is exactly

    Q(y) = ((n-2)/2) y_1^(D-2) sum_{1<=i<l<=n} (u_l-u_i)^2.

The terms of degree zero and one in these increments vanish. Every coefficient of Q is nonnegative. Combining this exact identity with the existing Lean-accepted coefficient nonnegativity gives the coefficientwise inequality g >= Q, because Q is an exact homogeneous-in-increments component of g, not merely a pointwise approximation.

In particular, for each j=2,...,n the coefficient of y_1^(D-2) y_j^2 in g is

    ((n-2)/2) (j-1)(n-j+1) > 0.

Every first partial derivative of g on the positive orthant is strictly positive. For j>=2 use the displayed positive monomial and nonnegativity of all remaining coefficients; for j=1 the same monomial has positive exponent D-2. Thus the original first conjecture holds even with the strict interpretation of “increasing”. This settles both original mathematical assertions using the already accepted second assertion. The supplementary calculation is not yet a Lean theorem.

## Proof of the quadratic identity

Use elementary finite probability as a compact notation for weighted polynomial expansions. Let A=n times the vector of counts in m independent draws from the uniform distribution on {1,...,n}. Then

    E[prod_i x_i^A_i] = ((sum_i x_i^n)/n)^m.

For the second term take independent Bernoulli(1/2) variables I_1,...,I_n. In factor k select x_k^m when I_k=1, otherwise select prod_{i != k} x_i^2. Its random exponent vector B has entries

    B_i = 2(n I_i - sum_k I_k + n-1).

Consequently E[prod_i x_i^B_i] equals the second term of g. Both A and B have sum D deterministically and each coordinate has mean m. Write J for the all-ones matrix, Id for the identity. Independence gives

    Cov(A) = m(n Id - J).
    Cov(B) = (n Id - J)^2 = n(n Id - J).

For A the formula follows by summing m independent categorical vectors scaled by n. For B use Cov(I)=Id/4 and (n Id - J)^2=n(n Id-J), since J^2=nJ. The difference is (n-2)(n Id-J).

For any fixed nonnegative integer exponent vector C of total D, the degree-two part of prod_i (t+u_i)^C_i is

    t^(D-2)/2 * ((sum_i C_i u_i)^2 - sum_i C_i u_i^2).

This follows directly from choosing two factors from the product of D linear factors. In subtracting the two expectations, the second term cancels because their coordinate means match. The outer products of their mean vectors also cancel, leaving

    t^(D-2)/2 * u^T (Cov(A)-Cov(B)) u
      = ((n-2)/2) t^(D-2) (n sum_i u_i^2 - (sum_i u_i)^2)
      = ((n-2)/2) t^(D-2) sum_{i<l} (u_l-u_i)^2.

The equal means similarly give the vanishing degree-one terms and both expectations have constant-in-increments term t^D. Put t=y_1. Since u_l-u_i is the sum of increments y_{i+1},...,y_l, exactly (j-1)(n-j+1) pairs contain y_j. This proves the diagonal coefficient formula. For j<k the coefficient of y_1^(D-2)y_j y_k is (n-2)(j-1)(n-k+1). No convergence or asymptotic estimate is needed.

## Exact arithmetic sanity check

The accompanying script checks the diagonal formula using independent, truncated rational polynomial multiplication for all 4,949 pairs n=3..100 and suffix sizes r=1..n-1. All assertions passed in Python. This is a finite sanity check, not a substitute for the universal argument above or a Lean kernel receipt.

## Disposition

No new catalog submission, no change to W09's completed claim, and no claim of independent community review. The earlier public credit is unchanged. A future formalization could prove the quadratic-component formula using finite multinomial and subset expansions and then the strict derivative result from the existing exact theorem. The new mathematical result is preserved as a disjoint review supplement on the existing W66 branch. The pinned Lean/Lake toolchain is not installed in this session, and the connected browser was unavailable; live signed priority could not be verified for any prospective new problem, so none was claimed.
