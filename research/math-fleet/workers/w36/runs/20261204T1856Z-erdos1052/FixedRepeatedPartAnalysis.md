# Fixed repeated background with an unbounded binary exponent

Research status: notes and elementary deductions, not a Lean proof of fixed-background finiteness. The root conjecture remains open. The independently compiled `SimplePrimeUniqueness.lean` result gives at most one simple-prime completion for each **fixed** binary exponent. It does not bound the exponents that admit a completion.

## Exact formulation

Fix an odd repeated background

\[
c=\prod_{r\in R}r^{e_r},\qquad e_r\ge2,
\qquad D=\prod_{r\in R}(r^{e_r}+1),
\]

where `R` is a finite set of distinct odd primes. The empty background `c=D=1` is allowed. Let `S` be a finite set of odd primes disjoint from `R`, and let `a>=1`. The putative unitary-perfect balance is

\[
(2^a+1)D\prod_{p\in S}(p+1)
=2^{a+1}c\prod_{p\in S}p. \tag{1}
\]

Thus the required simple-prime abundance is

\[
F(S):=\prod_{p\in S}\frac{p+1}{p}
=\rho_c(a):=\frac{2c}{D}\frac{2^a}{2^a+1}. \tag{2}
\]

For each fixed `a`, `SimplePrimeUniqueness.lean` applies with the positive natural coefficient `A=(2^a+1)D` and `B=2^(a+1)c`. Therefore there is at most one `S`. Conversely a fixed `S` can occur for at most one `a`, because `rho_c(a)` is strictly increasing. These are injectivity statements. An injective correspondence with a subset of the natural exponents can still have infinitely many members.

For fixed `c`, an upper bound `a<=A(c)` would suffice: there would be at most `A(c)` possible positive exponents, and at most one completion for each. Conversely finiteness gives such a bound by taking a finite maximum. The missing claim is exactly that the set of exponents admitting (1) is bounded. No such claim is established here.

The proved repeated-part estimate gives `D/c<4/3`, so the limit `2c/D` lies strictly above `3/2` and at most `2`. Equation (2) approaches that limit from below as `a` increases. Its monotonicity and limit do not forbid infinitely many distinct finite prime sets. In particular, uniqueness cannot be combined with convergence alone to conclude finiteness.

## Exact valuation restrictions

For every odd prime `r`, equation (1) implies

\[
v_r(2^a+1)+v_r(D)+\sum_{p\in S}v_r(p+1)
=v_r(c)+\mathbf1_{r\in S}. \tag{3}
\]

For the binary prime it implies

\[
v_2(D)+\sum_{p\in S}v_2(p+1)=a+1. \tag{4}
\]

These observations give sound background-specific obstructions:

- If an odd prime `r` outside `R` divides `D`, then it must belong to `S`. Moreover, `v_r(D)` must be one. In particular, an odd square divisor `r^2|D` with `r` not dividing `c` rules out every exponent `a` for this background.
- For `r` in `R`, the total contribution on the left of (3) has the fixed budget `e_r`. If `v_r(D)>e_r`, the background has no solution.
- For `r` in `S`, the left side of (3) is exactly one. Exactly one of the seed `2^a+1`, the fixed background factor `D`, or one simple successor `p+1` supplies `r`, and it supplies it only to the first power.
- Equation (4) yields `|S|<=a+1-v_2(D)`. This permits the number of simple components to grow with `a`; it does not give an upper bound on `a`.

The first two bullets can eliminate particular backgrounds before any exponent search. They do not imply that every fixed background is eliminated or has a finite exponent range.

For a concrete example, the fixed repeated background `c=7^2=49` has `D=50=2*5^2`. Since 5 is outside the background support, its right-hand valuation in (3) is at most one, while `v_5(D)=2`. Therefore this background admits no solution for any `a` and any simple-prime completion. More generally, for a single repeated component `c=r^e`, every odd square factor of `r^e+1` gives this obstruction, because `r` does not divide its own successor. This argument is elementary but remains notes-only here.

## What the supplier graph does and does not prove

For a simple prime `r`, an internal supplier is a prime `p` in `S` such that `r|p+1`. Since both primes are odd, `p+1>=2r`, so `p>=2r-1>r`. By (3), an internal supplier, when it exists, is unique. Following suppliers therefore moves strictly upward and must terminate in a finite set. Its terminal prime is supplied by `2^a+1` or by `D`.

Equivalently, for a fixed exponent one can start from odd prime divisors of `(2^a+1)D`, distinguish the fixed repeated recipients, and close under odd prime divisors of simple successors. These successor primes are smaller, so this is a finite computation for each fixed seed. Exact multiplicities, the repeated budgets, and the binary balance still have to be checked.

The terminal primes supplied by `D` belong to a fixed finite set. The terminal primes supplied by `2^a+1` have no bound independent of `a` from this argument. Termination for each finite seed is not a uniform bound over an infinite sequence of seeds.

Repeated recipients also change the graph structure that makes the squarefree case rigid: a repeated prime has a budget `e_r`, allowing several suppliers or a higher multiplicity. Treating every odd recipient as uniquely supplied would silently restore the squarefree hypothesis and is invalid for general `c`.

## A formal obstruction to discarding prime-power compatibility

`BinaryChainBoundary.lean` proves an explicit infinite family for the relaxed problem. For every `a>=1`,

\[
S_a=\{2^j+1:1\le j\le a\}
\]

has cardinality `a`, consists of positive odd distinct naturals, and satisfies

\[
(2^a+1)\prod_{q\in S_a}(q+1)=2^{a+1}\prod_{q\in S_a}q.
\]

This is the telescoping identity

\[
\prod_{j=1}^{a}\frac{2^j+2}{2^j+1}
=\frac{2^{a+1}}{2^a+1}.
\]

It already has the empty repeated background at the level of the relaxed equation, so the mere presence of a fixed coefficient does not repair the missing bound. It is **not** an infinite family of unitary perfect numbers: as soon as `a>=3`, both 3 and 9 are components, violating pairwise coprimality, and 9 violates simple primality. The Lean source explicitly proves the overlap and the negation of a uniform exponent bound for the stated relaxation. Any successful fixed-background argument must use information that this family fails, such as the prime support and its exact valuation compatibility.

## Primary literature checked

S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, proves the empty-background classification `6, 60, 87360`. His argument uses chains based at Mersenne primes, unique simple-prime suppliers, and explicit abundance estimates and case analysis. The proof is substantially more than uniqueness at each exponent. The squarefree assumption does not cover an arbitrary repeated background.

Primary source: <https://www.fq.math.ca/Scanned/27-4/graham.pdf> (read on 2026-12-04).

The primary paper of M. V. Subbarao and L. J. Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153, supplies fixed-binary-component and fixed-component-count finiteness, as already audited in `GlobalStrategy.md`. Neither condition holds uniformly in the proposed fixed-repeated-background family without an additional bound.

Primary source: <https://doi.org/10.4153/CMB-1966-018-4>.

Targeted searches for a general theorem with a fixed repeated or squarefull odd background did not locate a primary proof of the required uniform exponent bound. This is a limitation of this audit, not a claim that no such theorem exists. A recent nearly-squarefree preprint is mentioned by secondary pages, but its Zenodo record was inaccessible through the available reader; no mathematical assertion from that inaccessible preprint is used here.

## Concrete next mathematical targets

1. Formalize the easy background-only valuation obstructions above. These are genuine exclusions and do not assume an exponent bound.
2. For a specified fixed background, exploit its exact remaining repeated budgets together with the forced simple-prime closure. A certificate for a finite collection of exponents must be accompanied by an independent proof that larger exponents are impossible.
3. A uniform theorem would need an effective or noneffective reason that the moving seed `2^a+1` cannot be completed for arbitrarily large `a`. Candidate directions include a prime-support bound or a strict background-dependent abundance gap for all sufficiently large exponents. Neither is proved by the existing helpers.

No claim of fixed-background finiteness over unbounded `a`, and no claim of global finiteness, is made by this note.
