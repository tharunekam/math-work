# Independent review of the centered first-row budget

## Disposition

PASS for the new ordinary-mathematical claims in FIRST_ROW_CENTERED_BUDGET.md,
SHA256 aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd,
bound by author manifest
43b22f467b807bb8f5341146f5d2d45796256a0cc6464ad4186ed870a6efd095.
No source correction was requested. All author files and prior input files
listed in that manifest match their stated byte lengths and SHA256 hashes.

The report proves the complete positive mean/variance contribution and a
degree-nine failure of a coefficientwise mean-log comparison. It does not
prove or refute all first-row signs or the full catalogue sign.

Reviewer: integrality_review. This reviewer authored the earlier first-row,
complete-mean-operator, and quarter-obstruction inputs, which already have
separate independent reviews. This is not another independent approval of
those earlier authored proofs. The reviewer did not contribute to the new
orthogonal expansion, variance proof, centered budget, or degree-nine
derivation. An unused positive-denominator identity was supplied as prior
context and is disclosed in the author report. The root's prefreeze mean-log
suggestion and arithmetic contribution are likewise disclosed there.

## Scope and normalization checks

The finite model includes every odd prime through the coefficient bound N,
with inclusion probability 1/(p+1). The probability of a squarefree d is
1 divided by d times the full odd-prime normalizer. The orientation
R_d = product (1-x^e) to the power mu(e) retains the normalized d=1 factor
1-x and gives L_d=-log R_d with the claimed sign.

Every logarithmic multiple k is retained: Y_k is the product of
1-p I_p over odd primes dividing k, including when k is a prime power.
All expectations and products are finite in the truncated ring. Adding a
prime greater than the needed degree changes no needed coefficient. Therefore
choosing a larger N gives the same coefficient; this is the actual growing
cutoff and not a fixed-modulus tail argument.

For the first row, an additional divisor dilation would have to divide
gcd(1,n), so none occurs. Prime two contributes exactly
(2+(-1)^(n+1))/3. Thus the odd and full first-row signs are equivalent.
At n=9 that multiplier is one. The corresponding first-row term belongs to
the degree-ten anti-diagonal; no sign of the complete anti-diagonal is inferred.

## Universal proof checks

The indexing set for e is expressly restricted to squarefree odd integers
formed from the cutoff primes. This is essential for the orthogonality claim.
For W_p=p-p(p+1)I_p, direct expectation gives

    E W_p = 0,     E W_p^2 = p^3,     E W_p^3 = -p^4(p-1).

Expanding 1-pI_p=(1+W_p)/(p+1) gives the full identity
L=sum_e W_e F_e. Terms e with several prime factors have not been dropped.
For two distinct e and f, a prime in their symmetric difference occurs
exactly once in W_e W_f and kills its expectation. On the diagonal the
second moments multiply to e^3. Hence

    mean(L) = F_1,
    Var(L) = sum_(e>1) e^3 F_e^2

are exact series identities, and their claimed coefficient signs follow
from the explicitly nonnegative coefficients of F_e.

The equivalent logarithmic covariance formula follows by summing e^3 over
squarefree divisors of the odd part of gcd(i,j). It is a statement about
logarithmic coefficients Y_i and Y_j. It does not contradict the previously
proved negative covariance of nonlinear half-power coefficients.

The mixed check at index 15 correctly gives Var(Y15)=3527/576, including
15^3/24^2=375/64. That number is a contribution to the variance of Y15.
When interpreted as the corresponding logarithmic coefficient contribution,
the factors 1/15 from each logarithmic coefficient must also be retained.
The author does not claim this scalar is a coefficient of V at degree 15.
All other cutoff primes average out of this particular scalar because they
do not divide 15.

## Centered remainder and degree bounds

The M_r in the report are ordinary centered moment series E(L-mean L)^r,
not cumulants. No cumulant-generating-function identity is assumed.

Expanding the formal hyperbolic addition formula reproduces the exact
decomposition a=P+T. The variance coefficient is

    (1/4) sinh(mean(L)/2) Var(L).

The remaining even terms begin with M4, and the remaining odd terms begin
with M3, with exactly the stated factors 2, powers of two, and factorials.
All random factors inside each moment refer to the same selection D.

The centered logarithm starts at degree 3. Thus M_r starts at least in
degree3r, so the remaining series T starts at degree 9 and all sums are
finite at each coefficient. The structural positivity for a1 through a8
is justified by this degree argument. No numerical range is used to infer it.

The lower bounds for P_n follow from the positive mean-log coefficient
rho(n)/n and, when n>=7, from V6=3/16. They are bounds for P, not for a
without a lower bound on T. The unproved condition T_n>=-P_n is correctly
stated as the exact remaining first-row obligation; the proposed stronger
condition is explicitly unproved.

## Distinct arithmetic replay

The independent script INTEGRALITY_direct_degree9.py did not import or run
the author's logarithmic/exponential engine.

For each of the eight odd squarefree states on primes 3, 5, 7 it:

1. Multiplied the literal finite Euler factors through degree 9.
2. Obtained the constant-one square root by solving its square coefficient
   equations, then computed its reciprocal.
3. Recovered the logarithm separately by integrating -R'/R.
4. Built the deterministic mean-log baseline using a finite Taylor polynomial
   and another algebraic square-root/reciprocal calculation.

It also directly evaluated the eight corresponding states with prime two
adjoined and applied the probabilities 2/3 and 1/3. This reproduces the full
first-row entry without merely assuming the parity identity in the check.
A separate four-state literal divisor sum verifies the single Y15 variance
scalar. No series at degree 15 or coefficient range was computed.

The exact outputs include:

| Quantity | Independent value |
| --- | ---: |
| Actual a9 and full Gamma_(1,9) | 4753/98304 |
| Mean-log sinh reference at degree 9 | 4849/98304 |
| Difference | -1/1024 |
| Positive reservoir P9 | 5137/98304 |
| Variance contribution at degree 9 | 3/1024 |
| Remaining centered contribution T9 | -1/256 |
| Centered third-moment coefficient at degree 9 | -3/32 |
| Raw cubic coefficient at degree 9 | 641/1512 |
| Raw cubic defect | -3/64 |
| Raw fifth-order defect | 15/8 |
| Mixed scalar Var(Y15) | 3527/576 |

The frozen report's two independent degree-nine accounts agree: the centered
variance/third-moment calculation, and the raw cubic/fifth-order cancellation.
The defect disproves coefficientwise mean-log majorization. Both compared
coefficients are positive. It is not a counterexample to an ordinary
real-variable Jensen theorem.

## Reproduction and limits

From the author packet directory:

    python -B independent_review/INTEGRALITY_direct_degree9.py \
      --source FIRST_ROW_CENTERED_BUDGET.md \
      --source-sha256 aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd \
      --manifest MANIFEST.json \
      --manifest-sha256 43b22f467b807bb8f5341146f5d2d45796256a0cc6464ad4186ed870a6efd095

The independent review manifest binds this review, its structured counterpart,
the independent script/result, and the exact author source/manifest.
The universal proof was checked as mathematics; it was not inferred from the
finite replay. No author files, remote state, or frozen prior packets were
modified. There is no Lean/kernel-verification or general nonnegativity claim.
