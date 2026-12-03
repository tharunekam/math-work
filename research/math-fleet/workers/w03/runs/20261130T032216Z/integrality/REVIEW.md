# A086811: a complete arbitrary-index integrality argument

Date: 2026-11-30 UTC. Scope: independent mathematical review of the authorized repository, with no remote writes, target claims, submissions, or Lean verification. All files in this directory are review artifacts outside the repository worktree.

## Result and limits

For the **exact catalog definition**, the integrality half has a complete mathematical proof for every `n >= 2` and every prime `q > n`:

\[
M_n=n\prod_{p\le n}p,\qquad
b(n,q)=\frac12\sum_{d\mid M_n}\frac{M_n}{d}
\bigl([X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)\bigr)
\quad\Longrightarrow\quad b(n,q)\in\mathbb Z.
\]

The prime product is over primes. In particular, `M_n` is **not** an lcm and is **not** `n * product(p+1)`. The latter product appears only in the conversion from the averaged coefficient normalization.

The new step relative to the existing worker checkpoint is a partition-dependent pairing that handles odd composite indices as well as even indices. It does not require the paired prime to occur only once in `M_n`; every divisor with valuation at least two contributes zero to the relevant partition summand. It consequently removes the missing odd-index argument and gives a complete proof of arbitrary-index integrality, rather than merely extending a finite check.

This is not claimed as a new theorem: Gong published the integrality result in 2009. Her full proof was not retrievable during this review. The proof below is an independently developed derivation from elementary cyclotomic identities, the Möbius function, finite coefficient expansions, and Bertrand's postulate. It is not a reconstruction claimed to match her proof.

The catalog theorem also requires `0 <= b n q`. Nothing below proves that inequality. The existing statement is a conjunction, so this review does not solve the full catalog target. No Lean compiler or kernel was run.

## Repository evidence and the current obligation

The inspected branch was `research/math-fleet/w07`, pinned at commit
`b3743aa0cd21735bb579165c817724ee1893bde2`.

- Statement: `statements/oeis-a086811.lean`, blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.
- Checkpoint: `research/math-fleet/workers/w07/STATE.json`.
- Research: `research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md`, blob `af6d8b757ff99c2c7a04dd48172a103296c79a6b`.
- At this snapshot the matching tree inventory contains the statement and no exact A086811 proof or descendant file. This is a snapshot observation, not a live availability or ownership claim.

The exact Lean statement is:

```lean
theorem main : ∀ n q : ℕ, 2 ≤ n → q.Prime → n < q →
    (∃ z : ℤ, b n q = (z : ℚ)) ∧ 0 ≤ b n q := by
  sorry
```

The checkpoint explicitly calls for independent review of even-index parity and investigation of odd integrality. The proof below directly advances that obligation. The previously recorded even-index proof is consistent with this review: it uses a prime between `n/2` and `n` and coefficient support on the full 2-adic slice. The present proof replaces that case-specific construction with a prime chosen separately for each partition.

A live w07 lease was reported by the coordinator while this independent review was in progress. No w07 files were edited. Handoff should remain through the coordinator or the complementary review branch; live availability and any future submission remain separate questions.

## 1. The sign convention and removal of the auxiliary prime

Work in the formal power-series ring `Z[[X]]`. For each positive integer `d`, define

\[
F_d(X)=\prod_{e\mid d}(1-X^e)^{\mu(d/e)}.
\]

Each factor has constant coefficient one, so negative powers are well-defined integral formal series. The cyclotomic product identity gives

\[
F_1(X)=1-X=-\Phi_1(X),\qquad F_d(X)=\Phi_d(X)\quad(d>1).
\]

This exceptional sign must not be omitted. For `n >= 2` it causes no discrepancy in the polynomial coefficient: both `F_1` and `Phi_1` have zero coefficient at degree `n`.

Every prime factor of `M_n` is at most `n`: a prime factor of the first factor `n` is at most `n`, and the other factors are the primes at most `n`. Therefore `q > n` implies `q` does not divide any `d | M_n`.

For a prime `q` not dividing `d`, splitting divisors of `dq` into `e | d` and `qe | dq` gives the exact formal identity

\[
F_{dq}(X)=\frac{F_d(X^q)}{F_d(X)}.
\]

This is valid for `d=1` as well. Because `q > n` and the constant coefficient of `F_d` is one,

\[
F_d(X^q)\equiv1\pmod{X^{n+1}},\qquad
[X^n]F_{dq}=[X^n]F_d^{-1}.
\]

Also `dq>1`, hence `F_{dq}=Phi_{dq}`. Set

\[
C_d(n)=[X^n]\bigl(F_d+F_d^{-1}\bigr)\in\mathbb Z.
\]

We have proved, rather than assumed, that for the catalog range

\[
2b(n,q)=\sum_{d\mid M_n}\frac{M_n}{d}C_d(n)=:N_n\in\mathbb Z.\tag{1}
\]

All ratios `M_n/d` in (1) are integers because the sum is over positive divisors. This also proves independence of `q` in the stated range. It remains to prove that the integer `N_n` is even.

**Why `n=1` is excluded.** The catalog has `M_1=1`. For any prime `q>1`, its raw displayed formula with the standard `Phi_1=X-1` gives `b(1,q)=1`, since the two linear coefficients are both one. The normalized series formula gives zero, and OEIS assigns `A086811(1)=0` separately. Thus the restriction `n>=2` is mathematically essential for transferring this formula without a correction.

## 2. Every partition of a sufficiently large index misses an odd prime

Write

\[
S(t)=\sum_{\substack{p\le t\\p\text{ an odd prime}}}p.
\]

**Lemma 1.** `S(t)>t` for every integer `t>=5`.

**Proof.** For `t=5,6`, the sum is `3+5=8`; for `t=7,8,9`, it is `3+5+7=15`. These settle the five base cases. For `t>=10`, put `m=floor(t/2)>=5`. By strong induction, `S(m)>=m+1`. Bertrand's postulate supplies a prime `p` with `m<p<2m`. It is odd, is not counted in `S(m)`, and satisfies `p<=t`. Consequently

\[
S(t)\ge S(m)+p\ge(m+1)+(m+1)=2m+2>t.
\]

This completes the induction. ∎

**Lemma 2.** For a positive integer `a`, the sum of its distinct odd prime divisors is at most `a`.

**Proof.** The empty sum is zero. For one odd prime the sum equals the product. For two or more integers at least three, their product is at least their sum; this follows inductively from `uv>=u+v` when `u,v>=3`. Hence the sum of the distinct odd prime divisors of `a` is at most their product, which divides and is at most `a`. ∎

**Lemma 3.** For `n>=5`, each partition of `n` has an odd prime `p<=n` dividing none of its parts.

**Proof.** A partition can be specified by multiplicities `r_e>=0` with

\[
\sum_{e=1}^n e r_e=n.
\]

If every odd prime at most `n` divided a part with positive multiplicity, Lemma 2 would imply

\[
S(n)
\le\sum_{e:r_e>0}\ \sum_{\substack{p\mid e\\p\text{ odd prime}}}p
\le\sum_{e:r_e>0}e
\le\sum_{e=1}^n e r_e=n,
\]

contradicting Lemma 1. ∎

The missing prime can depend on the partition. There is no assertion that one prime avoids all partitions.

## 3. An integral coefficient expansion

For `z` in `{-1,0,1}` and a nonnegative integer `r`, define

\[
g(z,r)=[Y^r](1-Y)^z.
\]

This is always an integer. Explicitly, `g(z,0)=1`; for `r>0`, `g(-1,r)=1`, `g(0,r)=0`, and `g(1,r)` is `-1` at `r=1` and zero thereafter. Equivalently, `g(z,r)=(-1)^r binom(z,r)`, with the usual generalized binomial coefficient. The explicit three-case definition avoids needing any integrality theorem for generalized binomial coefficients.

Extend `mu(d/e)` to be zero when `e` does not divide `d`. Terms of degree at most `n` in `F_d^epsilon` depend only on factors with `e<=n`. The finite coefficient product formula therefore gives

\[
C_d(n)=\sum_{\lambda\vdash n}A_\lambda(d),\qquad
A_\lambda(d)=\sum_{\epsilon\in\{1,-1\}}
\prod_{e:r_e>0}g\bigl(\epsilon\mu(d/e),r_e\bigr).\tag{2}
\]

Here a partition `lambda` is the multiplicity vector `(r_1,...,r_n)`. Omitting factors with zero multiplicity is harmless because `g(z,0)=1`. Formula (2) is a finite sum of integers. At `n>0`, each partition has at least one positive multiplicity.

Substitution into (1), followed by interchanging finite sums, reduces the desired parity to the statement that each integer

\[
T_\lambda=\sum_{d\mid M_n}\frac{M_n}{d}A_\lambda(d)\tag{3}
\]

is even.

## 4. The partition-dependent divisor pairing

Fix `n>=5` and one partition `lambda`. Choose the odd prime `p<=n` supplied by Lemma 3. In particular, `p` does not divide any `e` with `r_e>0`, and `p` divides `M_n`.

**Lemma 4.** If `p^2` divides `d`, then `A_lambda(d)=0`.

**Proof.** For every used part `e`, either `e` does not divide `d`, in which case the extended `mu(d/e)` is zero, or `e` divides `d`. In the second case `p` does not divide `e`, so `p^2` still divides `d/e` and its Möbius value is zero. Thus all local exponents in (2) are zero. Each of the two products has a factor `g(0,r_e)=0` with `r_e>0`, so both products vanish. ∎

**Lemma 5.** If `p` does not divide `u`, then `A_lambda(pu)=A_lambda(u)`.

**Proof.** Because `p` divides none of the used parts, `e | pu` is equivalent to `e | u`. In the nondivisor case both extended Möbius values are zero. In the divisor case `p` does not divide `u/e`, giving

\[
\mu(pu/e)=-\mu(u/e).
\]

In formula (2), multiplication of all these Möbius values by `-1` merely swaps the `epsilon=1` and `epsilon=-1` products. Their sum is unchanged. ∎

Every divisor of `M_n` has valuation zero, one, or at least two at `p`. Lemma 4 removes the last class. The first two classes pair uniquely as `u,pu` with `u | M_n` and `p` not dividing `u`. The divisor `pu` really does divide `M_n`: `p | M_n`, while the `p`-free divisor `u` divides `M_n/p`. Thus all weights below are integers.

By Lemma 5, their total contribution to (3) is

\[
\begin{aligned}
\frac{M_n}{u}A_\lambda(u)
+\frac{M_n}{pu}A_\lambda(pu)
&=\left(p+1\right)\frac{M_n}{pu}A_\lambda(u).
\end{aligned}
\]

The factor `p+1` is even. Summing over the pairs proves that every `T_lambda` is even. Equations (1)–(3) now show that `N_n=2b(n,q)` is even, hence `b(n,q)` is an integer, for all `n>=5`.

Notice what this argument actually uses: the prime `p` is odd and divides `M_n`. It does not require `p` not to divide `n`, and it does not assume `v_p(M_n)=1`. The higher-valuation terms were treated explicitly, not discarded without justification.

## 5. The three boundary indices

These are exact finite polynomial/series calculations, independent of the particular prime `q>n` by Section 1. In the table, `C_d=[X^n](F_d+F_d^{-1})` and the entries are ordered by the listed divisors.

| n | M_n | Divisors d | C_d | Sum (M_n/d) C_d | b(n,q) |
|---|---:|---|---|---:|---:|
| 2 | 4 | 1, 2, 4 | 1, 1, 0 | 6 | 3 |
| 3 | 18 | 1, 2, 3, 6, 9, 18 | 1, -1, 1, -1, 0, 0 | 12 | 6 |
| 4 | 24 | 1, 2, 3, 4, 6, 8, 12, 24 | 1, 1, -1, 1, -1, 0, 1, 0 | 32 | 16 |

The polynomials needed are

\[
\begin{array}{llll}
F_1=1-X,& F_2=1+X,& F_3=1+X+X^2,& F_4=1+X^2,\\
F_6=1-X+X^2,&F_8=1+X^4,&F_9=1+X^3+X^6,&F_{12}=1-X^2+X^4,\\
F_{18}=1-X^3+X^6,&F_{24}=1-X^4+X^8.
\end{array}
\]

Their inverses are determined to degree `n` by multiplying out against the desired series and equating coefficients. The table establishes integrality for `n=2,3,4`. Together with Section 4 it completes the claimed theorem for every `n>=2`.

## 6. A reusable stronger lemma and a formalization boundary

The same argument proves a general statement that isolates the combinatorics from cyclotomic normalization:

> Let `M>0`, and let `P` be a finite set of odd prime divisors of `M`. For `k>0` with `k < sum_{p in P} p`, the integer
> `sum_{d|M} (M/d) [X^k](F_d + F_d^(-1))` is even.

Indeed, Lemma 2 shows that each partition of `k` misses a prime in `P`, and Section 4 applies unchanged. Applying this lemma with all odd primes at most `n`, together with Lemma 1 and the three small cases, gives the catalog integrality theorem. This is a useful isolated proof obligation even if the full conjunction remains out of reach.

A Lean development can keep the pieces separate:

1. Define the integral local coefficient `g` and a finite multiplicity-vector coefficient sum.
2. Prove the Möbius sign flip and square-factor vanishing for a part not divisible by `p`.
3. Prove parity of the weighted divisor sum by the valuation partition and the `u -> pu` bijection.
4. Prove the prime-sum bound with Bertrand and the elementary partition support inequality.
5. Bridge the coefficient expansion to the normalized cyclotomic formal series, then to the rational catalog definition.
6. Establish `n=2,3,4` exactly and package **only** the existential-integer conjunct.

These are mathematical interfaces, not verified Lean lemma names or a compiler-tested implementation. The existing w07 even-index method might be shorter to formalize as an intermediate helper; the all-index derivation provides an independent mathematical target and handles odd composites without assuming their integrality.

## 7. Exact arithmetic validation

The accompanying standard-library Python script performs finite cross-checks; it does not infer the theorem from them.

```bash
python3 validate_integrality.py --max-n 35 --partition-max-n 14
```

The saved `validation.json` records a successful run:

- All 34 values `b(n,q)` for `n=2..35` match the displayed OEIS sequence data.
- 2,498,726 coefficient positions agree between truncated Möbius-product computation and the logarithmic-derivative/Ramanujan-sum recurrence, counting both signs and all coefficient positions including constants and zeros.
- A further 2,498,726 coefficient positions verify the auxiliary-prime normalization for the first two primes greater than each index.
- For every partition of each `n=5..14` (496 partitions), every divisor summand was checked. There were 20,408 equalities `A_lambda(pu)=A_lambda(u)`, 2,394 higher-valuation zero checks, and 546 full partition-expansion comparisons.
- The `n=2,3,4` table and the `n=1` normalization exception are recorded explicitly.

The two coefficient algorithms share the same exact Möbius values but use different coefficient recurrences. The partition checks directly exercise the proof's pairing, including non-squarefree divisor indices. This is stronger diagnostic evidence than just checking the final sequence values, but it remains finite arithmetic rather than kernel verification.

## 8. Source audit and normalization to the historical average

Primary sources used:

1. Sherry Gong, [On a problem regarding coefficients of cyclotomic polynomials](https://doi.org/10.1016/j.jnt.2009.04.008), *Journal of Number Theory* 129 (2009), 2924–2932. The publisher's indexed abstract states integrality and eventual divisibility by every fixed natural number. The publisher page and PDF requests returned access errors; no full proof was read. [Publisher record](https://www.sciencedirect.com/science/article/pii/S0022314X0900136X).
2. Yves Gallot, Pieter Moree, and Huib Hommersom, [Value distribution of cyclotomic polynomial coefficients](https://arxiv.org/pdf/0803.2483), arXiv:0803.2483v1, 17 March 2008. The full primary preprint was retrieved. Definition 1, Lemma 1, and Theorem 4 establish the normalized coefficient framework and averaged-coefficient formula. Lemma 21 proves the twice-integral statement and a sharper odd-prime case; the all-index integrality question is listed as P6. This preprint predates Gong's result.
3. [OEIS A086811](https://oeis.org/A086811) supplies the catalog source and the displayed sequence values. Its indexed comment retains the older integrality conjecture wording despite its reference to Gong. It separately describes nonnegativity as a conjecture.

For a precise comparison, let the averaged coefficient be `(6/pi^2)e_n`. Theorem 4 of the primary preprint gives, in the present notation,

\[
e_n=\frac{1}{2\prod_{p\le n}(1+1/p)}
\sum_{d\mid M_n}\frac{C_d(n)}{d}.
\]

Multiplying by `n * product_{p<=n}(p+1)` gives exactly

\[
e_n\,n\prod_{p\le n}(p+1)
=\frac{n\prod_{p\le n}p}{2}
\sum_{d\mid M_n}\frac{C_d(n)}{d}
=b(n,q)\qquad(n\ge2).
\]

This establishes the normalization bridge symbolically. It also explains why the catalog uses a prime product in `M_n`, while the historical scaled average uses `p+1`.

The source findings justify attributing the already-known integrality result to Gong. They do not justify attributing this particular proof to Gong, claiming a new mathematical result, treating the OEIS comment as an up-to-date literature assessment, or asserting nonnegativity from a secondary summary. The remaining target gap is the inequality, plus formal verification of any isolated helper the coordinator elects to pursue.

### Positivity-source discrepancy

The primary preprint above states on page 8 that Möller's result gives rational `e_k`, then presents `0 <= e_k <= 1/2` as Conjecture 1, part 1. Its Table 2 has `e_1=0`; the paragraph following the conjecture reports verification only through `k=100`. The published 2011 version's indexed text preserves this distinction: [institutional PDF record](https://pure.mpg.de/pubman/item/item_3122532_2/component/file_3122533/moree_value_oa_2011.pdf).

By contrast, Sanna's [survey, arXiv:2111.04034v2](https://arxiv.org/pdf/2111.04034), page 14 (PDF page 16), says that Möller proved `e_j>0` for `j>=1`. That sentence is already false at `j=1` and conflicts with the cited primary account. It cannot serve as a proof of the inequality in this target. This audit does not establish that no subsequent proof exists; the defensible conclusion is that **nonnegativity is unproved by this review and is presented as conjectural in the retrieved primary paper and OEIS entry**. The stronger statement that it is globally still open today should be qualified unless a current specialist source is verified.
