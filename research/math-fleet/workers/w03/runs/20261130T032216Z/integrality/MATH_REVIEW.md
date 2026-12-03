# Independent mathematical review of the A086811 integrality argument

Reviewer: `/root/github_triage`. The reviewer did not develop the argument, edit
its source, or run a Lean compiler. This review is of the complete text in
`REVIEW.md` with SHA256
`2c2024bcc40ab85067eb11c3417bba6886187fba0854c2058ca9ea79cf47f5a1`.

## Disposition and exact scope

**PASS as an ordinary mathematical proof of the integrality conjunct for every
index in the catalog range.** No unresolved mathematical gap was found in that
claim. It is not a proof of nonnegativity, not a Lean/kernel verification, not
a complete proof of the catalog's conjunction, and not a novelty finding.

The reviewed theorem is:

\[
\forall n\in\mathbb N,\ n\ge2\quad\Longrightarrow\quad
\forall q\in\mathbb N,\ (q\text{ prime and }q>n)
\quad\Longrightarrow\quad b(n,q)\in\mathbb Z,
\]

where, exactly as in the pinned catalog statement,

\[
M_n=n\prod_{p\le n,\ p\text{ prime}}p,
\qquad
b(n,q)=M_n\sum_{d\mid M_n}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}.
\]

The original catalog definition was independently read from commit
`b3743aa0cd21735bb579165c817724ee1893bde2`, file
`statements/oeis-a086811.lean`, Git blob
`31c3f3fbfa261b0c95488b7a0810278c0473b284`. It defines `M n := n * primorial n`
and requires the conjunction of an integer witness and nonnegativity for all
`n,q` satisfying `2 ≤ n`, `q.Prime`, and `n < q`.

## Independent check of the normalization

For positive `d`, all factors in

\[
F_d(X)=\prod_{e\mid d}(1-X^e)^{\mu(d/e)}
\]

are units in the integral formal power-series ring. Thus both `F_d` and its
inverse have integer coefficients, including when negative exponents occur.
The cyclotomic identity gives `F_d=Phi_d` for `d>1`, but
`F_1=1-X=-Phi_1`. The proof explicitly handles this exceptional sign.
For every `n≥2`, the degree-`n` coefficients of both `F_1` and `Phi_1` are zero,
so replacing only that coefficient does not change the catalog sum.

Every prime dividing `M_n` is at most `n`. Therefore any prime `q>n` is coprime
to each positive divisor `d` of `M_n`. Splitting the divisors of `dq` into
`e` and `qe` with `e|d` gives

\[
F_{dq}(X)=F_d(X^q)F_d(X)^{-1}.
\]

This also holds when `d=1`. Since `q>n`, the numerator is congruent to one
modulo `X^(n+1)`. Because `dq>1`, its left-hand side is the actual cyclotomic
polynomial. Consequently, with

\[
C_d(n)=[X^n](F_d+F_d^{-1}),
\qquad
N_n=\sum_{d\mid M_n}(M_n/d)C_d(n),
\]

the exact rational catalog expression satisfies `2b(n,q)=N_n`. There is no
unaccounted sign at `d=1`, no dependence on a special choice of `q`, and no
unjustified division: `M_n>0` and every divisor `d` is positive and divides
`M_n`.

The stated `n=1` exception is correct. There `M_1=1`; both `Phi_1` and `Phi_q`
have linear coefficient one, giving raw `b(1,q)=1`, whereas the normalized
`F_1+F_1^-1` has linear coefficient zero. The restriction `n≥2` is necessary
for the uncorrected normalization bridge.

## Independent check of the missing-prime argument

The proof of `S(t)>t`, where `S(t)` is the sum of odd primes at most `t`, is
valid for every integer `t≥5`. The five base indices `5,...,9` are checked
explicitly. For `t≥10`, `m=floor(t/2)≥5` lies in the induction range, and
Bertrand supplies an odd prime `m<p<2m≤t`. It is not already counted by
`S(m)`. Thus

\[
S(t)\ge S(m)+p\ge 2m+2>t,
\]

including odd `t=2m+1`.

For each positive integer part `e`, the sum of its distinct odd prime divisors
is bounded by their product and hence by `e`. Summing that bound over the
distinct parts appearing in a partition is no larger than the full sum of
the parts with multiplicity. Therefore a partition of `n≥5` cannot contain
a part divisible by every odd prime at most `n`. Some odd prime `p≤n` divides
none of its used parts.

The dependence `p=p(lambda)` on the particular partition is legitimate. The
proof first expands the coefficient as a finite sum over partitions and then
proves parity separately for each partition. It never assumes one prime works
for all partitions simultaneously.

## Independent check of coefficients and divisor pairing

For a multiplicity vector `(r_1,...,r_n)` with `sum e*r_e=n`, the coefficient
expansion in the reviewed text is correct. Terms of factor degree above `n`
cannot contribute to coefficient `n`, even for the inverse series, and the
coefficient of `Y^r` in `(1-Y)^z`, for `z=-1,0,1`, has the three explicitly
given integral cases. The two signs account exactly for `F_d` and `F_d^-1`.

Write its partition summand as `A_lambda(d)`, extending `mu(d/e)` to zero
when `e` does not divide `d`. Fix the absent odd prime `p` for this partition.

1. If `p²|d`, then for each used part `e`, either `e` does not divide `d`,
   or `p²` divides `d/e` because `p` does not divide `e`. Both cases give
   local Möbius value zero. A positive partition has at least one used part,
   and its positive multiplicity makes `g(0,r_e)=0`. Thus both products
   vanish and `A_lambda(d)=0`.
2. For `p` not dividing `u`, the condition that `p` divides none of the used
   parts gives `e|pu` if and only if `e|u`. In the divisible case,
   `mu(pu/e)=-mu(u/e)` by coprimality with `p`; in the other case both
   extended values are zero. The sign reversal swaps the two products in
   `A_lambda`, proving `A_lambda(pu)=A_lambda(u)` exactly.
3. Divisors with `p`-valuation zero and one pair bijectively as `u,pu`.
   The paired divisor `pu` does divide `M_n`: a `p`-free divisor `u` of
   `M_n` divides `M_n/p`, since `p|M_n`. Every divisor of higher valuation
   has already been removed by the proved zero statement. This does not
   require `v_p(M_n)=1`, nor does it require `p` not to divide `n`.
4. The paired weighted sum is

   \[
   (M_n/u)A_\lambda(u)+(M_n/(pu))A_\lambda(pu)
   =(p+1)(M_n/(pu))A_\lambda(u).
   \]

   All factors are integers, and `p+1` is even. Negative values of
   `A_lambda` cause no difficulty for divisibility by two.

These four observations prove evenness of every partition's weighted sum,
and hence of `N_n`, for every `n≥5`.

## An explicit integer witness

The argument yields a useful stronger scope statement: the integer can be
chosen independently of `q`. For each partition `lambda` of `n≥5`, choose
the least absent odd prime `p_lambda≤n`. Define

\[
z_n=\sum_{\lambda\vdash n}
\sum_{\substack{u\mid M_n\\p_\lambda\nmid u}}
\frac{p_\lambda+1}{2}\,
\frac{M_n}{p_\lambda u}\,A_\lambda(u).
\]

This is a finite sum of integers. The pairing proves `N_n=2z_n`, so
`b(n,q)=z_n` for every prime `q>n`. It gives an explicit witness for the
catalog's existential-integer conjunct without introducing a new assumption.
This display is a reviewer clarification of the existing argument, not an
additional formalized result.

## Boundary indices and generalized lemma

The reviewer independently recomputed the three boundary tables by the
displayed small cyclotomic polynomials and their reciprocal series:

| Index | `M_n` | Weighted numerator `N_n` | Integer `b(n,q)` |
| --- | ---: | ---: | ---: |
| 2 | 4 | 6 | 3 |
| 3 | 18 | 12 | 6 |
| 4 | 24 | 32 | 16 |

The coefficient lists in the reviewed report are correct. Because the
normalization already holds uniformly in every prime `q>n`, these calculations
settle the whole boundary range, not only particular sampled primes.

The generalized lemma is also correct: for `M>0`, a finite set `P` of odd
prime divisors of `M`, and `0<k<sum(P)`, the weighted degree-`k` coefficient
sum of `F_d+F_d^-1` is even. The same support inequality yields a prime of
`P` absent from each partition, and the same divisor pairing applies. The
strict condition `k>0` correctly excludes the empty-partition issue in the
higher-valuation zero argument.

## Validation and remaining work

The reviewer read the supplied validation script and its saved output. The
script's truncated product and logarithmic-derivative recurrences agree with
the displayed definitions, and its partition checks exercise both the
sign-swap and higher-valuation classes. The reported finite counts are
supporting diagnostics; this acceptance rests on the universal argument.
The large finite scan was not rerun by this reviewer.

The source/history discussion was not independently re-researched in this
review. Its attribution and source-access caveats must be retained. In
particular, this report certifies neither historical novelty nor the global
current status of the nonnegativity question.

The material remaining steps are a faithful Lean formalization of the proved
integrality statement and a separate argument for nonnegativity if the full
catalog conjunction is pursued. Compiler acceptance, exact-target ownership,
submission eligibility, and any external publication remain separate gates.

No repository or remote files were changed by this mathematical review.
