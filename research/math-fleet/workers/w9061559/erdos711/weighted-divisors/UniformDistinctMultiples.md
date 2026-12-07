# A weighted-divisor refinement for distinct multiples in every interval

Let F(n) be the least H such that every H consecutive integers contain distinct representatives a₁,...,aₙ with d dividing a_d for 1≤d≤n. All logarithms below are natural.

**Theorem.** As n tends to infinity,

    F(n) ≤ n^(4/3) exp((1/2+o(1)) (log n / log log n)^(2/3)).

This statement quantifies over **every interval and every row 1,...,n**. It refines the factor exp(O(log n/log log n)) in Theorem 1.1 of Chen and Korsky's August 2026 preprint. Their exponent 4/3 is retained. The open interval length in Erdős 711(i) differs from this slot convention by one. The requested n^(1+o(1)) asymptotic remains unresolved.

The proof uses Chen and Korsky's progression-union lemma and an exact divisor identity. Its principal step is to group the moduli by a multiplicative weight. The weight reduces the maximum number of row divisors of a difference and pays for that reduction through its mean over all row labels.

## 1. The combinatorial input

For a set D of distinct positive row periods, take one arithmetic progression S_d of the same even length L≥4 in an interval of H integers for each d∈D. Write κ(D,H)=max_{1≤h≤H} #{d∈D:d|h}. Chen and Korsky, Lemma 2.1, prove that if the union of these progressions contains at most |D| points, then L³≤C κ(D,H)² |D| for an absolute C. The lemma permits arbitrary starts. The constant only affects a bounded factor in what follows.

In fact their counting bounds allow C=16. In the bipartite incidence graph of their two parity subprogressions per row the number of the specified three-edge paths is at least (L/2−1)|D|L(L−1)≥3|D|L³/16 when the union has at most |D| points. Midpoint recovery and Cauchy–Schwarz bound it above by 2√2 κ²|D|²≤3κ²|D|². The ratio gives the claimed convenient choice.

## 2. An exact divisor weight

Fix a large dyadic scale X. It suffices first to match rows X/2<d≤X. Set R=log X, ℓ=log R, E=(R/ℓ)^(2/3), and let

    λ = (3/2) R^(−1/3) ℓ^(−2/3),
    w(d) = ∏_{p|d} (1−p^(−λ)),      w(1)=1.

The product uses distinct prime divisors. For every positive integer h one has

    Σ_{d|h} d^λ w(d) = h^λ.                                      (1)

For h=p^a the nonconstant terms are p^(jλ)−p^((j−1)λ), 1≤j≤a, and telescope with the constant term. Multiplicativity proves (1). Hence for any H≥1 and h≤H,

    Σ_{X/2<d≤X, d|h} w(d) ≤ (2h/X)^λ ≤ (2H/X)^λ = V.           (2)

The quotient H/X in (2) is important for the leading constant.

Define U=Σ_{d≤X} w(d)^(−2). Expand w(d)^(−2) as a product of 1 plus the nonnegative terms w(p)^(−2)−1. Summing the resulting squarefree divisor expansion with floor(X/a)≤X/a gives

    U ≤ X ∏_{p≤X} [1+(w(p)^(−2)−1)/p].                         (3)

Divide the row labels into intervals 2^(−j−1)<w(d)≤2^(−j), j≥0, with D_j the rows in that interval. Then

    |D_j| ≤ U 2^(−2j),
    κ(D_j,H) ≤ 2^(j+1) V,
    κ(D_j,H)² |D_j| ≤ 4 U V².                                  (4)

The same bound applies to every subfamily of D_j. There are only O(R log R) nonempty weight classes: w(p)≥1−2^(−λ)≫λ, and the number of distinct prime factors of d≤X is ≤R/log 2. Thus log(1/w(d))=O(R log R). This number of classes costs exp(o(E)) in the final interval width.

## 3. The average cost and its leading constant

Take Y=R^(2/3)/ℓ². For p≤Y, the logarithm of each factor on the right of (3) is O(log R), because w(p)≫λ. Counting even all integers up to Y gives O(Y log R)=O(R^(2/3)/ℓ)=o(E). For p>Y put u=λ log p and use e^u−1≥u to see that

    (1−e^(−u))^(−2)−1 = 2/(e^u−1)+1/(e^u−1)² ≤ 2/u+1/u².

Ordinary prime number asymptotics and partial summation give

    Σ_{p>Y} 1/[p(log p)²] = (1+o(1))/(2(log Y)²),
    Σ_{p>Y} 1/[p log p] = O(1/log Y).

For example partial summation of π(t)~t/log t against 1/[t(log t)²] gives the integral ∫_Y^∞ dt/[t(log t)³] to relative o(1), with the endpoint contributions of order (log Y)^(−3). Therefore (3) implies

    log(U/X) ≤ (1+o(1))/(2λ²(log Y)²) + O(1/(λ log Y)) + o(E)
             = (1/2+o(1)) E.                                    (5)

Here log Y=(2/3+o(1))ℓ, and 1/(λ log Y)=O(E^(1/2)). This argument uses the ordinary prime number theorem only. Upper bounds of Chebyshev's order suffice to deduce the same form with an unspecified absolute coefficient.

## 4. Constructing the disjoint intervals

Fix any ε>0. Choose L to be the least even integer at least X^(1/3) exp((1/2+ε)E), and put H=ceil(X)L. One actual H-slot interval per nonempty weight class is enough. For this chosen H, log(2H/X)=(1/3+o(1))R, so that by (2)

    log V ≤ (1/2+o(1)) E,
    4 C U V² ≤ X exp((3/2+o(1))E) < L³                         (6)

for all sufficiently large X. These estimates apply to this explicit H without any assumption about F.

In the interval reserved for D_j, take L consecutive multiples of each d∈D_j. They exist because d≤X and the interval has at least Ld consecutive slots. If Hall's condition failed, some nonempty S⊆D_j would have union of its chosen progressions of size less than |S|. The progression-union lemma and (4) would give L³≤4C U V², contradicting (6). Thus this interval matches every modulus in D_j. The intervals are disjoint between classes and scales, so all choices remain distinct.

Take X=n,n/2,n/4,... down to a fixed cutoff, using ceil(X) in the interval allocations. Their row ranges partition the integer labels. The finitely many small moduli can each receive their own block. Above the cutoff the width cost at scale X is at most O(R log R)·ceil(X)L. The geometric sum of X^(4/3) is O(n^(4/3)), and E(X) is eventually increasing. The polynomial in log n and rounding losses have logarithm o(E(n)). For each ε>0 the constructed width is thus at most n^(4/3) exp((1/2+ε+o(1))E(n)). Let ε decrease. This proves the theorem for every starting integer.

For comparison, writing λ=c R^(−1/3)ℓ^(−2/3) gives the coefficient 3/(8c²)+2c/9 for log L−R/3. Its minimum is 1/2 at c=3/2. This optimization pertains to the displayed proof, without any assertion of optimality for the matching problem.

## 5. Finite verification and provenance

The companion `check_jordan_weights.js` checks (1) exactly for positive integer values of λ and every h in each of six specified horizons. It checks the exact rational Euler-product and quotient bounds, and the three-factor class inequality against the actual maximum divisor counts. There are 52,925 divisor identities across the six trials. Its rational arithmetic uses integers of arbitrary size. `node check_jordan_weights.js` reproduces jordan-weights-receipt.json. A separate integer-weight implementation checks the weighted partition argument against 250,824 finite differences; it uses an alternative weight that suffices for the unspecified-constant refinement. Finite replays check the algebra and implementations. The asymptotic proof is above.

The argument was independently reviewed against the actual hypotheses of the progression-union lemma. This is a written result with finite exact audits. It has no claimed Lean or registry acceptance. The positive native checker verdicts for the separate modular reduction and for its Hall sublemma do not certify this analytical result.

[Chen and Korsky, Improved Bounds for Distinct Multiples in Intervals, Theorem 1.1 and Lemma 2.1, arXiv:2607.26450v2](https://arxiv.org/abs/2607.26450v2).
