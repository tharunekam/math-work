# The finite bound for OEIS A265733

For every decimal length $4\le n<720$, at most $4n$ of the $n$-digit primes have at least $n-1$ digits equal to 1. Tharun’s Lean proof establishes this for all 716 lengths. Its final declaration, `OMA.solution`, supplies the finite hypothesis `OMA.R_oeis_a265733_R1.H1` of reduction R1. The reduction’s other hypothesis, H2, concerns an unbounded range beginning at $n=720$. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/e61e86bef86176b0eb2b0ba4987c83a481f344eb/reductions/oeis-a265733.R1.lean)

## From decimal digits to a counting bound

Let $a(n)$ be the count in the statement. Its definition filters the integers in $[10^{n-1},10^n)$ by primality and by the number of ones in their decimal expansion. Write $R_n=(10^n-1)/9$ for the $n$-digit repunit. The Lean source constructs it by the recursion $R_0=0$ and $R_{n+1}=1+10R_n$.

A decimal expansion of length $n$ containing at least $n-1$ ones has at most one exceptional position. If every digit is 1, the number is $R_n$. Otherwise there are an index $0\le i<n$, counted from the units digit, and a replacement digit $d\in\{0,2,3,4,5,6,7,8,9\}$ for which the number equals

$$
R_n+(d-1)10^i.
$$

The proof derives this description by induction on the list of digits and applies it to the actual decimal expansion of each counted prime. Integer arithmetic in the expression permits $d=0$. In particular, the set of replacement pairs includes changing the leading 1 to 0. Such a change can enlarge the candidate set while preserving coverage of every eligible prime. The digit classification and the argument bounding the cardinality of an image are adapted from reduction PR #175412. [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/175412)

Let $M$ be the product of the primes up to and including 251. Every counted prime of length at least four is at least 1000, hence coprime to each prime factor of $M$. Define $S_M(n)$ to be the number of replacement pairs whose associated integer is coprime to $M$. Every counted prime belongs to the set formed by inserting $R_n$ into the image of these surviving pairs. The image has at most $S_M(n)$ elements, and inserting one integer increases its size by at most one. This proves the Lean lemma `card_bound`,

$$
a(n)\le 1+S_M(n).
$$

The allowance of one covers the repunit at every length. The argument requires no primality test for the repunit and no injectivity proof for the mapping from replacement pairs to integers.

## Why one divisor per length suffices

For a positive divisor $m$ of $M$, define $S_m(n)$ by the same count with $m$ in place of $M$. If an integer is coprime to $M$, it is coprime to $m$. Thus $S_M(n)\le S_m(n)$. This is the direction needed for an upper bound. If a chosen divisor satisfies $1+S_m(n)\le 4n$, then both preceding inequalities give $a(n)\le 4n$.

The certificate supplies a divisor separately for each length. At a leaf for length $k$, `by decide +kernel` checks both $M\bmod m=0$ and the bound on the survivor count. The counting function visits every position below $k$ and every digit below 10, excludes 1, and evaluates the integer gcd. The lemmas `digitCount_eq` and `positions_eq` identify that recursive calculation with the cardinality used in the proof. The decision tree routes the input to its leaf by comparisons on $n$ and proves $n=k$ there. For example, the first leaf checks $k=4$ with $m=42$.

An independent arithmetic replay reconstructed the 716 singleton leaves and recomputed the gcds using the closed-form repunit modulo each leaf’s divisor. It checked 2,329,506 replacement pairs. The smallest value of $4n-(1+S_m(n))$ was zero, attained in 39 rows. Those 39 equalities concern the sieve upper bound. The exact prime counts may be smaller. [Independent scope and arithmetic review](independent-scope-review.json)

## Scope and checker evidence

Registered H1 assumes $4\le n$, $n<720$, and $4n<\operatorname{bound}(n)$, where the reduction already proves $a(n)\le\operatorname{bound}(n)$. The third hypothesis singles out the lengths where the earlier estimate leaves the desired inequality open. The final Lean proof uses the first two hypotheses to invoke its finite certificate and can discard the third. Its last leaf is $n=719$. The reduction still requires H2 to deduce the universal assertion about the normalized sequence.

Tharun (@tharunekam) authored original candidate commit `3a3698cb726eecb1be7568065892e525af306c56`. The 111,812-byte proof has Git blob `0021c5f02293ab3615a4fb18fe1ff93492c21642` and SHA-256 `9aac2ba772cb47a3283372f7db2d39926636d89ebd2c59e58c37a611beb3091b`. The December 3 official checker accepted those bytes. [Archived verdict](https://github.com/tharunekam/math-work/blob/be089268bc42ea7721a1e0ad97f09f7ff6f5fa38/research/math-fleet/workers/w07/runs/20261203T0756Z-a265733-54d670a7-helper/receipts/20261203T083427Z/verdict.json)

Official run `47258474687` checked the same bytes against canonical base `e61e86bef86176b0eb2b0ba4987c83a481f344eb` with Lean 4.33.1. It exited successfully, reported no errors, and printed exactly `propext`, `Classical.choice`, and `Quot.sound` as dependencies of `OMA.solution`. The fresh raw verdict has SHA-256 `216071e01e3dc7e397a59bfdee05c931a44a8d0974198a5746036f5d8d3edcc8`. [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47258474687)
