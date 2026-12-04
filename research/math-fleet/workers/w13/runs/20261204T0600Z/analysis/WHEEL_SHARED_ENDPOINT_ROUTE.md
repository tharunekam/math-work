# Shared-endpoint cofactors: exactness and a quantitative tail obstruction

## A compiled interface with no square correction

Let M(b) be the recursively defined primorial wheel, let `n=M(b)t` with
t>0, assume b≥3, and consider K≤b/2. The new
`WheelCutoffExactness.lean` combines the two established source developments
without weakening their premises. It proves:

1. Every cofactor `q_k=n/k-1` in this prefix is nonsquare. The retained
   primorial in n/k contains 3, so `q_k mod 3=2`.
2. Every predecessor `n-k=k*q_k` is nonsquare. Its two displayed factors are
   coprime, and a square product of coprime positive integers would make
   each factor square.
3. Under `B²<n-K≤(B+1)²` and K≤B, the complete cutoff count satisfies
   `P(n,K)=2*A(n,K;B)` exactly. The one-square correction proved in
   `CommonCutoffMass.lean` vanishes throughout this prefix.

The combined file has source SHA-256
`1527234b84488de11779e8a2bb11a42e04d271a640f156d515a7dfc1258c5213`.
Its strict checker exited zero in 61.089491912 seconds, with all three new
audited declarations depending only on `propext`, `Classical.choice`, and
`Quot.sound`. The complete namespace bodies of the two earlier sources are
copied and attributed to their exact source hashes, with their diagnostic
print commands omitted. The new statements concern this constructed family;
they do not apply merely from `360360∣n`.

## Exact additional shared-endpoint relations

The same endpoint supplies stronger relations than pairwise coprimality
alone:

\[
k(q_k+1)=n,\qquad kq_k-\ell q_\ell=\ell-k.
\]

Multiplying the first K factorizations gives

\[
\prod_{k=1}^K q_k={n-1\choose K}.
\]

Indeed multiplication by K! turns both sides into
`product_{k=1}^K(n-k)`, and K! is positive. Pairwise coprimality then gives

\[
\tau\!\left({n-1\choose K}\right)=\prod_{k=1}^K\tau(q_k).
\]

These are ordinary mathematical deductions here, not additional compiled
declarations. They do not yet give an effective lower bound for the weighted
sum `sum_k tau(k)*tau(q_k)` needed for mass excess. In particular, the
universal product lower bound obtained from one prime factor per cofactor
remains compatible with every cofactor being prime. The existence of such
simultaneous primes is not asserted.

There is also an exact finite sieve description. All prime factors of M(b)
are at most b. For a prime p>b, M(b) is invertible modulo p, and

\[
p\mid q_k(t)\quad\Longleftrightarrow\quad
t\equiv kM(b)^{-1}\pmod p.
\]

The K residues are distinct because K≤b/2<p. Hence exactly K classes modulo
p make at least one cofactor divisible by p. For primes p≤b there are no
such classes, since all q_k are −1 modulo p. For any finite set F of primes
above b, the Chinese remainder theorem therefore gives exactly

\[
\prod_{p\in F}(p-K)
\]

classes modulo `product F` avoiding every tested prime at every prefix
cofactor. This is a statement about finite congruence conditions. It does
not make the cofactors prime, estimate their divisor counts at a particular
t, or establish an infinite family of prime tuples. The exact common-endpoint
correlation is known at this level, but it does not force compositeness or a
large divisor count by a finite modular covering argument.

## Exponential cost of the whole common-multiple prefix

Because 2K≤b, every positive integer through 2K divides n. Consequently

\[
L(2K):=\operatorname{lcm}(1,\ldots,2K)\mid n.
\]

The elementary binomial-coefficient bound gives

\[
\boxed{4^K\le(2K+1)L(2K)\le(2K+1)n.}
\]

For completeness, each binomial coefficient `choose(2K,j)` divides L(2K):
its exponent at a prime p is at most `floor(log_p(2K))`. Thus each is at
most L(2K), and summing the 2K+1 coefficients gives the displayed bound.
The exact supporting results already exist in the pinned Mathlib source as
`Nat.choose_dvd_lcmUpto` and `Nat.two_pow_le_mul_lcmUpto` in
[NumberTheory/Chebyshev.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean).
Their statements and proofs were inspected in the local pinned source;
this note does not claim a new compilation of that large import closure.

This lower bound limits the length of a completely controlled
common-multiple prefix to logarithmic order in n. It is independent of any
prime-tuple assumption on the cofactors.

## Why a fixed-power universal tail estimate cannot finish this construction

Suppose a construction proves every required budget only through shift K
and tries to finish all larger shifts by the uniform bound

\[
\tau(m)\le C m^{1/r},\qquad C>0,\quad r>0
\]

with fixed C and r. Comparing this bound directly to the first unchecked
budget, at shift K+1, requires

\[
C(n-K-1)^{1/r}\le K+3,
\]

which implies

\[
n\le K+1+\left(\frac{K+3}{C}\right)^r.
\]

The upper bound is polynomial in K, while the common-multiple prefix forces
`n≥4^K/(2K+1)`. For fixed C and r these two conditions allow only bounded
K and bounded n. Thus this precise prefix-plus-uniform-power-tail method
cannot construct unbounded candidates. The statement does not say that the
actual tail fails; it says the specified bound cannot certify that tail.

### Explicit sixth-power cutoff

For r=6 and C≥1, the preceding necessary comparison implies

\[
n\le K+1+(K+3)^6.
\]

Together with `4^K≤(2K+1)n`, this forces

\[
\boxed{K\le14,\qquad n\le24\,137\,584.}
\]

Here is a complete arithmetic proof. Put
`F(K)=(2K+1)(K+1+(K+3)^6)`. Direct integer calculation gives

\[
4^{15}-F(15)=19\,362\,384>0.
\]

For K=j+3 with j≥0, polynomial expansion gives

\[
\begin{aligned}
4F(K)-F(K+1)={}&6j^7+223j^6+3480j^5+29345j^4\\
&+142710j^3+391755j^2+536781j+247594>0.
\end{aligned}
\]

Induction therefore gives F(K)<4^K for every K≥15, contradicting the two
bounds. Finally `n≤15+17^6=24,137,584` for K≤14. The polynomial expansion
and integer constants were checked by exact symbolic/integer arithmetic;
this comparator proof is not yet a separately compiled Lean theorem.

## Consequence for further research

The complete packing count and the true mass now agree exactly on this
growing prefix. The remaining obstacle is not pairing loss. The shared
cofactor relations give exact coprimality, congruence counts, and a binomial
product, but none of these facts currently controls the needed divisor-count
sum pointwise. The exponential prefix cost also prevents simply attaching
a fixed sixth-power tail estimate to obtain a large witness.

A successful next argument would need additional control beyond this
common-multiple prefix, a tail estimate that uses much more of the candidate
structure, or a construction of a different kind. No uniform mass bound,
actual full witness, or full-root exclusion has been proved here.
