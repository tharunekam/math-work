# Growing cofactor structure in the primorial-wheel family

## Result and current boundary

There is a useful unconditional interaction across a growing set of shifts. For the wheel from `AdaptiveDivisorBoundary.lean`, put

\[
M(0)=1,\quad M(b)=P(b)M(\lfloor b/2\rfloor),\quad n=M(b)t,
\]

where `P(b)` is the primorial and `t>0`. For every `1 <= k <= floor(b/2)`, define `q_k=n/k-1`. Then:

1. `P(b)` divides `n/k`, so no prime at most `b` divides `q_k`.
2. `gcd(k,q_k)=1`, and `n-k=k*q_k` exactly.
3. Distinct cofactors `q_k` and `q_l` in this entire growing prefix are coprime.
4. The actual divisor budget is exactly

\[
\tau(n-k)=\tau(k)\tau(q_k)\le k+2.
\]

`PrimeCofactorStructure.lean` proves these assertions without a simultaneous-primality hypothesis. The exact source compiled cleanly with the pinned toolchain; its matching receipt is recorded below. These facts do not assert that the displayed budgets hold. No constructive full witness or uniform bad-shift theorem has been obtained.

## Why the whole primorial remains in the quotient

The recursive construction makes every positive integer at most `floor(b/2)` divide `M(floor(b/2))`. Consequently, for such a shift `k`,

\[
\frac{n}{k}=P(b)\frac{M(\lfloor b/2\rfloor)}{k}t.
\]

This is stronger than merely knowing `k|n` or that a few small prime powers divide `n`. All primes through `b` remain in the quotient after removing `k`. Thus `q_k` is congruent to `-1` modulo each of those primes. In particular it shares no prime factor with `k`.

The multiplier must be positive. It ensures `n/k>0`, so the predecessor `n/k-1` is ordinary subtraction with `(n/k-1)+1=n/k`. At `t=0`, natural subtraction would produce zero and the roughness statement would be false. This positivity condition is explicit throughout the formal proof.

The helper is more general than this family: if `n>0`, `k>0`, and `k*P(B)|n`, then the same prime exclusion holds through `B`. If also `k<=B`, the divisor count factors multiplicatively. The wheel is an explicit unconditional source of those hypotheses for a growing prefix.

## A real correlation between different shifts

For two shifts `k<l`,

\[
kq_k=n-k,\qquad lq_l=n-l.
\]

Any common prime of `q_k` and `q_l` would therefore divide `l-k`. Since `0<l-k<=b`, that prime would be at most `b`, contradicting the preceding prime exclusion. Hence every large prime belongs to at most one cofactor in the prefix.

This gives exact multiplicativity across the cofactor product:

\[
Q=\prod_{k=1}^{K}q_k
\quad\Longrightarrow\quad
\tau(Q)=\prod_{k=1}^{K}\tau(q_k),
\qquad K\le\lfloor b/2\rfloor.
\]

The displayed product identity is the ordinary consequence of the formally proved pairwise coprimality. The Lean file proves the individual coprimality and exact shifted divisor-count identities; it does not add this product corollary merely to enlarge the helper suite.

There is also an exact local description as `t` varies; the following residue calculation is an ordinary mathematical consequence, not an additional Lean declaration in this file. For a prime `p>b`, the wheel contains no factor `p`, and `k<p` for every prefix shift. Therefore

\[
p\mid q_k
\quad\Longleftrightarrow\quad
M(b)t\equiv k\pmod p.
\]

The bad multiplier residues are `k*M(b)^{-1}` modulo `p`, one distinct residue for each shift. For primes at most `b`, there are no bad residues at all. At every larger prime there are `K<p` distinct bad residues. Thus this growing family of linear forms has no fixed prime divisor. This is a local arithmetic statement; it does not prove that a multiplier making all forms prime exists, let alone that one lies in a prescribed bounded range.

## Why a product-only contradiction does not follow

Assume temporarily that all budgets through `K` hold. They imply

\[
\tau(Q)\le
\prod_{k=1}^{K}\left\lfloor\frac{k+2}{\tau(k)}\right\rfloor.
\]

If all cofactors are greater than one, pairwise coprimality supplies the elementary lower bound `tau(Q)>=2^K`. However, the proved inequality `2*tau(k)<=k+2` shows that every factor on the right is at least 2. The lower and upper bounds are compatible term by term. Roughness and pairwise coprimality therefore do not produce a contradiction through this comparison.

Indeed, as abstract factorization constraints they can be realized for every finite `K` by choosing distinct primes greater than `b`; each chosen cofactor then has exactly two divisors. Those abstract choices need not satisfy the common-endpoint identities `k(q_k+1)=n`. The identities must remain part of any argument attempting to rule out an actual endpoint. Dropping them and appealing only to the product of divisor counts loses the difficult arithmetic condition.

Likewise, a growing prefix does not force every cofactor to be prime. The budget and multiplicativity force primality of a nontrivial cofactor only when `3*tau(k)>k+2`. The elementary estimate `tau(k)<=2*sqrt(k)` shows this mechanism stops at bounded shifts: for `k>=36`, `3*tau(k)<=k`, so a prime-square cofactor is compatible with the budget. More generally, a cofactor that is a product of any fixed number `r` of distinct primes has divisor count `2^r`, and that count is compatible with all sufficiently large individual shift budgets. This observation concerns individual budgets; it is not a simultaneous construction of the cofactors.

## The bounded-multiplier interface

The verified wheel satisfies `M(b)<=16^b`. Therefore

\[
1\le t\le16^b
\quad\Longrightarrow\quad
n=M(b)t\le256^b.
\]

All divisors through `b` still divide `n`. Consequently the paired-count obstruction from the earlier work persists for any library capped at `floor(log_256 n)` throughout this multiplier family. This gives a large family within which additional cofactor conditions could be imposed, but supplies no multiplier satisfying them.

For the actual divisor budgets, the newly identified growing prefix has length about `b/2`. The endpoint can be exponential in `b`; the known generic power bounds on the divisor function leave a much longer potentially relevant final interval. Passing this prefix therefore does not justify passing all shifts. Neither an unconditional prime-tuple theorem nor a quantitative bounded prime-tuple theorem is used here.

A purely roughness-based upper estimate also leaves a large gap. If `R>1` and all prime factors of a positive cofactor exceed `R`, then

\[
\tau(q)\le2^{\Omega(q)}\le
2^{\log q/\log R}.
\]

With `q` potentially exponential in `b` and only `R` comparable to `b`, this bound is exponential in `b/log b`, much larger than a linear-in-`b` cofactor budget. Improving roughness alone within this construction does not automatically provide the desired exact divisor bound. Conversely, the budget implies an upper bound on the number of **distinct** prime factors through `2^{omega(q)}<=tau(q)`; it does not justify replacing `omega` by `Omega` in that necessary condition.

## Relation to current primary results

[Lau, arXiv:2604.15042v3, Theorem 1.3](https://arxiv.org/html/2604.15042v3) proves infinitely many endpoints satisfying `Omega(n-k)<=C log k` for every `1<k<n`, for some sufficiently large absolute constant `C`. The standard conversion `tau<=2^Omega` gives a power bound in `k`, whose exponent does not establish the exact linear budget here. No result from that paper is imported into these Lean helpers.

## What remains mathematically necessary

A successful constructive argument must choose an actual multiplier and control all relevant shifted divisor counts, including shifts beyond the growing coprime prefix. A successful contradiction must exploit the shared endpoint and exact linear relations more strongly than roughness, pairwise coprimality, and elementary product bounds. The variable-shift structure above is now explicit and verified, but neither missing assertion has been proved.

## Exact verification record

- Source: `PrimeCofactorStructure.lean`.
- Source SHA-256: `054a38bc1bee71fcd9cd098e8a7b795c2d61d2ac449af111236aa89a4dfe12c8`.
- Receipt: `PrimeCofactorStructure.receipt.json`; raw stdout: `PrimeCofactorStructure.stdout.log`.
- Strict command: `lean-direct -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false` on the absolute source path.
- Lean 4.33.1, FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Exit zero in 1.823865 seconds, unchanged source, no warnings. Seven printed axiom closures contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Scope: unconditional structural helpers only; `full_root_proved=false` and no official full-target acceptance asserted.
