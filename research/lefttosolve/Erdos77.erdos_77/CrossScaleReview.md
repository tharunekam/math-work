# Erdős 77: review of the moment bound and its cross-scale limitation

Research review, 2026-12-04. The original value-and-convergence problem remains open.

## 1. Frozen formal checkpoint and statement audit

The second checked source, complete checker output, and command receipt are frozen at
`checkpoints/coupled_moments_m2/`. Source SHA-256:

`12f0ed5d44d2bd04bbe15560242a612d8cc59e60f3a7ec66128353d3faf54118`.

The decisive Lean lemma is `Erdos77Moments.coupled_moment_of_deletion`. For a finite graph `G`, finite vertex-set families `F,H`, and naturals `q,A,B`, it assumes:

- Every common neighborhood of an ordered `q`-tuple has size at most `A` plus the number of members of `F` it contains, and the analogous assertion holds for the complement and `H`.
- Every member of `F` has at most `B` common neighbors in `G`; every member of `H` has at most `B` in the complement.

Writing `N=Fintype.card V`, it proves

\[
N(N-1)^q\leq
2^{q-1}\left(2AN^q+(|F|+|H|)B^q\right).
\tag{1}
\]

This is precisely the `p=1` integer inequality in the research note after distributing the right side. The tuple model permits repeated coordinates and therefore counts exactly `N^q` tuples. The common-neighborhood orientation is corrected by graph symmetry in `subset_commonTuple_iff`; it introduces no directed-graph hypothesis.

To apply (1) to a `(k,k)`-Ramsey-avoiding coloring, take the families of monochromatic `s`-sets, `A=R(s,k)−1`, and `B=R(k−s,k)−1`. The deletion and common-neighborhood hypotheses still need the actual Ramsey specifications; the generic lemma does not hide them. The count `|F|+|H|≤binom(N,s)` uses `s≥2`. A set of size zero or one is a clique in both colors, so that restriction must remain when invoking this count.

The Lean lemma permits `q=0`, where its integer conclusion remains true but is weaker than the usual normalized convexity expression. Use `q≥1` to match the written normalized formula. No positivity of `N` is needed for the integer lemma; `N≥1` is needed when its proof is interpreted using normalized expectations.

## 2. Leading-exponent criterion, including thinning

Consider a putative subsequence of avoiding colorings with

\[
\log N=ck+o(k),\quad s=\theta k+o(k),\quad q=tk+o(k),
\qquad0<\theta<1,\quad t>0.
\]

Suppose available off-diagonal upper bounds give

\[
\log A\leq ak+o(k),\qquad \log B\leq bk+o(k).
\]

Use only the unconditional census bound `M_s≤binom(N,s)`. Its logarithm is at most

\[
\theta c k^2+o(k^2).
\]

Allow also the research note's unformalized thinning parameter

\[
p=\exp(-rk+o(k)),\qquad r\geq0.
\]

The left side of the normalized inequality has exponential order

\[
\exp\bigl((c-t\log2-r)k+o(k)\bigr).
\]

The first right-side term has order at most `exp(ak+o(k))`; the clique term has logarithm at most

\[
\bigl(\theta c+t(b-c)-r\theta\bigr)k^2+o(k^2).
\]

Consequently, strict inequalities

\[
r+t\log2<c-a,
\qquad r\theta+t(c-b)>\theta c
\tag{2}
\]

are sufficient to contradict the putative subsequence. These are sufficient tests, not equivalences for all possible lower-order regimes.

### Exponential thinning does not improve this test

For nonnegative `r,t` satisfying the first inequality in (2),

\[
r\theta+t(c-b)
\leq (r+t\log2)
\max\left(\theta,\frac{c-b}{\log2}\right).
\]

The branch with maximum `θ` cannot exceed `θc`, because `a≥0`. Thus success requires the other branch and in particular

\[
\boxed{(c-a)(c-b)>\theta c\log2.}
\tag{3}
\]

Conversely, if (3) holds and `c>a,b`, one can take `r=0` and choose

\[
\frac{\theta c}{c-b}<t<\frac{c-a}{\log2}.
\]

Therefore, in this proportional-parameter leading-exponent test with the trivial census bound, allowing exponentially small `p` adds no strength. The proven `p=1` route already has the full reach of test (2). This conclusion does not rule out improvements from an actual clique census, lower-order estimates, or a different combinatorial inequality.

## 3. A precise obstruction with the classical off-diagonal bounds

The Erdős–Szekeres estimate yields the entropy profile

\[
g(x)=(1+x)\log(1+x)-x\log x,\qquad0<x\leq1,
\]

with continuous extension `g(0)=0`. Thus one may use

\[
a=g(\theta),\qquad b=g(1-\theta).
\]

Let `c₀=g(1)=log4=2log2`. Then for every `0<θ<1`,

\[
\boxed{
(c_0-g(\theta))(c_0-g(1-\theta))
\leq \theta c_0\log2.
}
\tag{4}
\]

### Proof of (4)

The function `g` is concave, because

\[
g'(x)=\log(1+1/x),\qquad
g''(x)=-\frac1{x(1+x)}<0.
\]

Its chord between zero and one gives

\[
c_0-g(\theta)\leq c_0(1-\theta).
\]

Since `g'` decreases,

\[
c_0-g(1-\theta)
=\int_{1-\theta}^1g'(u)\,du
\leq\theta g'(1-\theta).
\]

Finally, `u↦u log(1+1/u)` increases for `u>0`, since its derivative is

\[
\log(1+1/u)-\frac1{1+u}>0.
\]

Therefore `(1−θ)g'(1−θ)≤g'(1)=log2`. Multiplication proves (4).

For fixed nonnegative `a,b`, the function

\[
\frac{(c-a)(c-b)}c=c-a-b+\frac{ab}c
\]

increases whenever `c>max(a,b)`, since its derivative is `1−ab/c²>0`. It follows from (4) that criterion (3) cannot hold for **any** `c≤log4` with `c>a,b` when these classical off-diagonal bounds are substituted.

Thus this particular leading-exponent application of the coupled moment theorem, fed only the classical off-diagonal entropy bounds, cannot improve the exponential base four. This is a proved limitation of the proposed argument, not a statement that the finite theorem is false or useless.

Modern off-diagonal improvements can change the profile and may permit an improved upper bound. They still supply a bound on `limsup log R(k)/k`; the calculation contains no diagonal `liminf`. To conclude equality of limsup and liminf, one would need a proved mechanism transferring the small diagonal values on a subsequence into sufficiently strong **uniform** off-diagonal estimates at the scales where the larger values occur. Mere monotonicity gives `R(s,k)≤R(k,k)`, which has `a=b=c` and contributes no positive gap in (3).

No such transfer is proved here. Calling the infimum of exponents generated by an upper-bound procedure the actual Ramsey exponent would introduce an unproved tightness assertion.

## 4. Another exact limitation: fixed boundary data in the Pascal recurrence

Consider any positive boundary values at indices `i=M` or `j=M`, and define an upper-bound array beyond that boundary by equality in

\[
U(i,j)=U(i-1,j)+U(i,j-1).
\]

If all boundary values are at least one, induction gives

\[
U(k,k)\geq\binom{2(k-M)}{k-M}.
\]

The right side has `k`-th root tending to four. Therefore improving only finitely many boundary Ramsey values and propagating them with the Pascal recurrence cannot lower its exponential base. An improved exponential rate requires additional structural input, rather than greater precision in a fixed finite table. This statement concerns that recurrence-based bound, not the true Ramsey numbers.

## 5. Betts arXiv:1208.4618v9: exact failed step

Primary full text: https://arxiv.org/html/1208.4618v9

Theorem 2.2 uses an unjustified comparison of distances in equation (40). Theorem 2.1 assumes convergence of residual sequences, which already entails convergence of the Ramsey roots. Its neighboring-term comparison alone would not imply the Cauchy property asserted in Corollary 2.1.

The decisive independent failure is Lemma 5.2, specifically equations (108)–(110): it asserts a bound uniform over the open unit disc for `f_n(z)=(1−z)^(1/n)`. Lemma 5.3 then substitutes an `n`-dependent point approaching the boundary. The claimed uniform bound is false. These observations identify mathematical gaps; they do not disprove the still-open convergence conjecture.

### Direct counterexample to the asserted analytic step

For each fixed real `0≤z<1`,

\[
f_n(z)\longrightarrow1.
\]

But for `z_n=1−2^{-n}`,

\[
f_n(z_n)=\frac12
\]

for every `n`. More generally, for any sequence `a_n∈[1/2,3/4]`, the points `z_n=1−a_n^n` remain in `(0,1)` and satisfy `f_n(z_n)=a_n`. Choosing `a_n` to oscillate gives a nonconvergent sequence of values uniformly bounded away from zero. Positivity of all cluster values does not repair the substitution.

### A countermodel retaining increasing integer inputs

For a sharper check of the analytic inference, define for large `n`

\[
u_n=\left\lfloor\exp\left(n\left(\log2+\frac1{10}\sin\log n\right)\right)\right\rfloor.
\]

Let `h(x)=x(log2+(sin log x)/10)`. Its derivative is

\[
h'(x)=\log2+\frac{\sin\log x+\cos\log x}{10}
\geq\log2-\frac{\sqrt2}{10}>0.
\]

Moreover the derivative of `exp(h(x))` eventually exceeds one, so `u_n` is eventually strictly increasing. Rounding is negligible on the exponential scale, and

\[
u_n^{1/n}=2\exp\left(\frac1{10}\sin\log n\right)+o(1).
\]

The roots have distinct subsequential limits `2e^{-1/10}` and `2e^{1/10}`, both strictly between `sqrt2` and four, while the ratio of consecutive roots tends to one. Also `u_n≤binom(2n−2,n−1)` eventually, because its upper exponential base is below four. Setting

\[
z_n=1-\frac{u_n}{\binom{2n-2}{n-1}}
\]

reproduces the same factorization used by the paper, with `0<z_n<1`, but its second factor does not converge. This is an analytic countermodel, **not** a proposed sequence of Ramsey numbers.

## 6. A positive consequence for actual near-diagonal Ramsey numbers

The moment inequality does yield a one-coordinate comparison, without any unproved census assumption. For every fixed integer `s≥2`,

\[
\boxed{
\limsup_{k\to\infty}\frac{R(k,k)}{R(k-s,k)}\leq 2^s.
}
\tag{5}
\]

No novelty claim is made; this is a consequence derived from the checked finite relation. It is not a convergence theorem for the diagonal roots.

In particular the `s=2` consequence is weaker than the finite inequality
`R(k,k)≤4R(k−2,k)+2`. One can verify that bound directly: writing
`B=R(k−2,k)−1`, every monochromatic edge has at most `B` common neighbors in its
color, so `3M_3≤binom(N,2)B`. The triangle identity (11) of `strategy.md` gives
`M_3≥N(N−1)(N−5)/24`. For `N≥2`, combination yields `N≤4B+5`, and applying it to
`N=R(k,k)−1` gives the stated bound. Thus no improvement should be claimed from
the `s=2` asymptotic statement. A bibliographic lead is Chung–Grinstead,
*A survey of bounds for classical Ramsey numbers*, J. Graph Theory 7 (1983),
25–37; the author-hosted scan is
https://fanchung.ucsd.edu/mypaps/fanpap/70asobfcrn.PDF .

### Proof

Let `N=R(k,k)−1`, `A=R(s,k)−1`, `B=R(k−s,k)−1`. The classical recurrence gives `A=O_s(k^{s−1})`. The elementary random-coloring lower bound makes `N` exponential in `k`, so for every fixed `ε>0` one has `A=o(N^ε)`.

Suppose along a subsequence that `B/N≤ρ<2^{−s}`. Choose a fixed sufficiently small `ε>0`, and put

\[
q=\left\lfloor(1-\epsilon)\log_2 N\right\rfloor.
\]

The left side of the normalized moment inequality is bounded below by a positive constant times `N^ε`, since `q=O(log N)` and `(1−1/N)^q→1`. The clique error is at most

\[
\binom Ns\rho^q
\leq O\left(N^{s+(1-\epsilon)\log_2\rho}\right).
\]

Because `log₂ρ<−s`, one can choose `ε` so that the displayed exponent is below `ε`. Both right-side terms are then `o(N^ε)`, a contradiction. Removing the harmless `−1` terms gives (5).

The exponential lower bound used here needs no sharp Ramsey asymptotic. For example, with `n=floor(2^{k/4})`, the expected number of monochromatic `k`-sets in a uniformly random coloring is at most `2 n^k 2^{−k(k−1)/2}<1` for sufficiently large `k`. This already suffices to compare the polynomial `A` with powers of `N`.

### A uniform sublinear-decrement form

The same proof gives, for every integer sequence `2≤s(k)=o(k)`,

\[
\boxed{
\limsup_{k\to\infty}
\frac{\log(R(k,k)/R(k-s(k),k))}{s(k)}\leq\log2.
}
\tag{6}
\]

Indeed, the binomial estimate gives

\[
\log A\leq O\left(s\log\frac{e(k+s)}s\right)=o(k)=o(\log N).
\]

If `B/N≤exp(−(log2+δ)s)` for a fixed `δ>0`, take a fixed `ε>0` with

\[
\epsilon<(1-\epsilon)\frac\delta{\log2}.
\]

With the same `q`, the logarithm of the clique error is at most

\[
s\log N\left(\epsilon-(1-\epsilon)\frac\delta{\log2}\right)+O(s),
\]

which tends to minus infinity; meanwhile the left side grows like `N^ε` and `A=o(N^ε)`. This contradiction proves (6).

### Why this still does not propagate the diagonal liminf

After one step, the relevant parameter pair is `(k−s,k)`, not `(k−s,k−s)`. Applying the analogous two-color argument there can control the larger of

\[
R(k-2s,k),\qquad R(k-s,k-s).
\]

It does not force the second term to carry the bound. An iteration may keep reducing only one coordinate. To turn this into a diagonal scale comparison, one needs a proved mechanism controlling the imbalance or relating these two off-diagonal values. Such a mechanism is absent from the moment argument.

Even a hypothetical bound of the form `R(k)/R(k−1)≤4+o(1)` would not itself prove root convergence: the increasing-integer countermodel in section 5 has eventually bounded consecutive ratios and still has two distinct root limit points. Local control of growth and a comparison between separated scales are different requirements.

Equations (5)–(6) are mathematical derivations in this note; they have not been added as Lean code because they do not close the missing cross-scale step.

## Assessment

The finite coupled moment relation is sound and the formal checkpoint matches the written `p=1` inequality. Its classical-entropy specialization has the explicit obstruction (4). Current off-diagonal upper bounds can strengthen the upper envelope but do not by themselves connect a large diagonal scale to a small diagonal subsequence. Betts's proposed analytic bridge fails at a verifiable uniformity claim. No cross-scale convergence mechanism has been proved in this review, and no additional Lean helper code was added.
