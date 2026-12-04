# Complete solution of MO474969

Source: [Pablo Spiga, inequality involving factorials, MathOverflow, July 13, 2024](https://mathoverflow.net/questions/474969/inequality-involving-factorials).

## Exact statement and status

Let p,a,m be integers with 2 ≤ p ≤ m and 0 ≤ a ≤ p−1. Define

\[
F(b)=\frac{(a+pb)!}{a!\,b!},\qquad
w_b=\binom mb p^{-b}(1-p^{-1})^{m-b}.
\]

Then

\[
\prod_{b=1}^{m} F(b)^{w_b}\le F(m)^{1/p}.
\]

Every factorial ratio is positive; all powers and inequalities above are in the real numbers. The proof below applies to every allowed integer p, including composite p.

The complete Lean proof has passed its standalone kernel and exact-statement guard checks. This is not an official project verdict or an upstream merge: catalog admission and statement review remain prerequisites for a proof PR. The proposal explicitly discloses the completed proof. We make no claim that a bounded literature search establishes world priority or that this elementary convexity application is a new general theorem.

## Proof

First, F(0)=1. For every nonnegative integer k,

\[
\frac{F(k+1)}{F(k)}
=\frac{\prod_{i=1}^{p}(a+pk+i)}{k+1}.
\]

Because 0 ≤ a ≤ p−1, the index p−a belongs to {1,…,p}. The corresponding numerator factor is

\[
a+pk+(p-a)=p(k+1).
\]

Canceling k+1 therefore gives the exact identity

\[
\frac{F(k+1)}{F(k)}
=p\prod_{\substack{1\le i\le p\\i\ne p-a}}(a+pk+i).
\]

All remaining factors are positive and increase with k. Consequently the successive ratios F(k+1)/F(k), and hence their logarithms, are nondecreasing.

Write d_k=log F(k+1)−log F(k). The average of the first b terms of a nondecreasing sequence is at most the average of its first m terms, for 1 ≤ b ≤ m. Since log F(0)=0, telescoping yields

\[
\log F(b)=\sum_{k=0}^{b-1}d_k
\le\frac b m\sum_{k=0}^{m-1}d_k
=\frac b m\log F(m).
\]

The same bound holds for b=0. This is the endpoint chord bound for the convex sequence log F(b).

All weights w_b are nonnegative. Their first moment is

\[
\sum_{b=0}^{m}b\,w_b=\frac m p.
\]

For completeness, this follows by using b binom(m,b)=m binom(m−1,b−1), taking one factor 1/p outside the sum, and applying the binomial theorem to the remaining sum with probabilities 1/p and 1−1/p.

Multiply the chord bound by w_b and sum. The b=0 summand vanishes, giving

\[
\log\!\left(\prod_{b=1}^{m}F(b)^{w_b}\right)
=\sum_{b=1}^{m}w_b\log F(b)
\le\frac{\log F(m)}m\sum_{b=1}^{m}b\,w_b
=\frac1p\log F(m).
\]

Exponentiation, which preserves order, proves the claimed inequality. No primality hypothesis, finite search, approximation, or unproved auxiliary conjecture is used.

## Formal verification identifiers

- Solution declaration: `OMA.solution`.
- Proposed target declaration: `OMA.S_mo_474969.main`.
- Full proof SHA256: `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8`.
- Proposed statement SHA256: `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac`.
- Kernel receipt SHA256: `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248`.
- Lean version: 4.33.1; Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.
- The exact root-qualified type guard passes, and the solution depends only on `propext`, `Classical.choice`, and `Quot.sound`. The proposed statement file is the project's usual theorem stub; the independent solution does not depend on its `sorry` axiom.

The preserved kernel receipt was produced on December 3, 2026 at 11:47 UTC. This publication continuation recovered and compared the exact unchanged artifact bytes; it does not claim a new Lean run.

