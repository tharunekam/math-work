# Erdős 77: a coupled clique-moment inequality

Research note by the prize-scout subagent, 2026-12-04. Root worker: w16.

## Status and scope

This note does **not** prove convergence of the diagonal Ramsey exponential rate and does not identify its value. It develops an unconditional finite inequality on actual Ramsey numbers through common neighborhoods, clique counts, and alteration. No conjectural hypothesis is used in that inequality. The passage from it to a limiting exponential rate remains open.

The argument is separate from the previously exhausted lexicographic-product and coordinatewise-square amplification attempts. It does not assume the previous conditional sampling quantities `F_k`, `D2`, or `D3` satisfy any asymptotic estimate. No claim of publication-level novelty is made: dependent random choice and alteration are established methods; the coupled, clique-only formulation below is derived here for this investigation.

The exact upstream target is

```lean
Filter.Tendsto
  (fun k : ℕ => (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))
  Filter.atTop (𝓝 Erdos77.erdos_77.answer)
```

and the answer-valued task requires an explicit value. A bounded interval for possible limit points, a convergent subsequence, or convergence of an auxiliary optimization procedure does not settle it.

## 1. Definitions

Write `R(a,b)` for the least number of vertices forcing a red `K_a` or blue `K_b`, and `R(k)=R(k,k)`. Let a red/blue complete graph on `N ≥ 1` vertices contain neither a red nor a blue `K_k`.

For a color `c`, let:

- `d_c(v)` be the degree of vertex `v` in color `c`;
- `N_c(S)` be the common color-`c` neighborhood of a vertex set `S`;
- `C_{c,s}` be the collection of color-`c` cliques with exactly `s` vertices;
- `M_s = |C_{red,s}| + |C_{blue,s}|`.

Fix integers `2 ≤ s ≤ k−1` and `q ≥ 1`. Put

\[
A=R(s,k)-1,\qquad B=R(k-s,k)-1.
\]

For `s ≥ 2`, a vertex set cannot be a clique in both colors, so

\[
M_s\leq\binom Ns.
\tag{1}
\]

For every `S ∈ C_{c,s}`, one also has

\[
|N_c(S)|\leq B.
\tag{2}
\]

Indeed, a color-`c` clique of size `k−s` in this common neighborhood would complete `S` to a color-`c` `K_k`; an opposite-color `K_k` is already forbidden. Common neighborhoods are disjoint from `S` because the graph has no loops. This includes `s=k−1`, where `B=R(1,k)-1=0`.

## 2. The exact inequality

For every real `0 ≤ p ≤ 1`,

\[
\boxed{
2pN\left(\frac{N-1}{2N}\right)^q
\leq
2A+p^s M_s\left(\frac BN\right)^q.
}
\tag{3}
\]

Consequently, without knowing the clique census,

\[
\boxed{
2pN\left(\frac{N-1}{2N}\right)^q
\leq
2A+p^s\binom Ns\left(\frac BN\right)^q.
}
\tag{4}
\]

These hold for every actual `(k,k)`-Ramsey-avoiding graph, in particular for `N=R(k)−1`.

### Proof

First fix a color `c` and any induced vertex set `W`. Deleting at most one vertex for each color-`c` `s`-clique leaves a set with no such clique. The opposite-color `K_k` remains forbidden, so that surviving set has size at most `A`. Therefore

\[
|W|-|C_{c,s}(W)|\leq A.
\tag{5}
\]

Choose an ordered `q`-tuple `T` of vertices uniformly and independently, with replacement. Let `U=N_c(T)`. Then independently retain each vertex of `U` with probability `p`, obtaining `W`. Exact counting gives

\[
\mathbb E|W|
=p\sum_v\left(\frac{d_c(v)}N\right)^q
\]

and

\[
\mathbb E|C_{c,s}(W)|
=p^s\sum_{S\in C_{c,s}}
\left(\frac{|N_c(S)|}N\right)^q.
\]

Take the expectation of (5), then use (2):

\[
p\sum_v\left(\frac{d_c(v)}N\right)^q
\leq A+p^s|C_{c,s}|\left(\frac BN\right)^q.
\tag{6}
\]

Sum (6) over the two colors. Since `d_red(v)+d_blue(v)=N−1`, convexity of `x↦x^q` on the nonnegative reals gives, separately for every vertex,

\[
\left(\frac{d_{red}(v)}N\right)^q+
\left(\frac{d_{blue}(v)}N\right)^q
\geq 2\left(\frac{N-1}{2N}\right)^q.
\]

This proves (3), and (1) gives (4).

The clique-only deletion is intentional. Ordinary dependent random choice removes arbitrary bad `s`-sets, though only cliques need be prevented in this application. Keeping the two colors coupled retains the exact `M_s` and uses the fact that their `s`-clique families are disjoint. Bounding each color separately by `binom(N,s)` would lose a factor of two in the last term after normalization.

## 3. A finite integer certificate for an actual Ramsey upper bound

Suppose integer bounds `R(s,k) ≤ A+1` and `R(k−s,k) ≤ B+1` have already been proved. Let `p=a/b` with integers `0≤a≤b`, `b>0`. Clearing denominators in (4) gives the necessary condition

\[
a b^{s-1}N(N-1)^q
\leq
2^q A b^sN^q
+2^{q-1}a^s\binom Ns B^q.
\tag{7}
\]

Thus a strict reverse inequality in (7) is an entirely finite certificate that `R(k)≤N`. Every arithmetic quantity in this certificate is an integer. No floating-point or asymptotic approximation is required.

The parameter `p` can be optimized before selecting a nearby rational certificate. Set

\[
L=2N\left(\frac{N-1}{2N}\right)^q,
\qquad E=\binom Ns\left(\frac BN\right)^q.
\]

One needs `max_{0≤p≤1}(Lp−Ep^s)>2A` for a contradiction. If `E=0`, take `p=1`. Otherwise the maximizing value is

\[
p_* = \min\left(1,\left(\frac L{sE}\right)^{1/(s-1)}\right).
\]

This is a way to generate candidate certificates; the final comparison should still use (7).

### Boundary checks

Taking `s=k−1`, `q=1`, `p=1` gives `B=0` and

\[
N-1\leq2(R(k-1,k)-1).
\]

Applying this to `N=R(k)−1` recovers

\[
R(k)\leq2R(k-1,k),
\]

the diagonal instance of the Erdős–Szekeres recurrence. There is no claim that this special case improves it.

For `k=3`, use `s=2`, `A=R(2,3)-1=2`, `B=0`, `q=1`, `a=b=1`. At `N=6`, (7) would say `30≤24`, so the certificate proves `R(3)≤6`. At `N=5` it reads `20≤20`, consistent with the pentagon coloring. These checks catch both the `R−1` and the factor-of-two conventions.

## 4. What is still needed for an exponential consequence

The stronger form (3) points to a concrete structural quantity: the number of monochromatic `s`-sets in an actual critical coloring, where `s` is proportional to `k`. This is not an estimate supplied by the proof.

To make the limitation explicit, consider a hypothetical subsequence with

\[
\log N=ck+o(k),\quad s=\theta k+o(k),\quad q=tk+o(k),
\]

and estimates

\[
\log A\leq ak+o(k),\quad
\log B\leq bk+o(k),\quad
\log M_s\leq mk^2+o(k^2).
\]

With `p=1`, the left side of (3) has logarithm

\[
(c-t\log2)k+o(k).
\]

The `2A` term is dominated if `c−t log2>a`. The clique term has logarithm at most

\[
\bigl(m+t(b-c)\bigr)k^2+o(k^2).
\]

It is negligible if `m+t(b−c)<0`. Thus the two strict inequalities

\[
\frac m{c-b}<t<\frac{c-a}{\log2}
\tag{8}
\]

would exclude that subsequence, provided `c>b` and all the stated asymptotic estimates were proved. Equivalently, a sufficient strict condition is

\[
m\log2<(c-a)(c-b).
\tag{9}
\]

These are **conditional diagnostic formulas**, not results establishing the hypotheses. The unconditional census bound (1) only gives `m≤θc`. A substantially smaller `m` would require real structural information about critical colorings. Random-graph intuition cannot be substituted for that information.

Even an improved upper exponential bound obtained this way would still not prove equality of liminf and limsup, much less identify their common value. A limit proof needs an additional relation between different clique-size scales. None is established in this note.

## 5. Relation to recent primary literature

The 2026 note *On the ratio of R(k,ℓ) and R(k,ℓ+1)* proves that the consecutive ratio tends to one when `k` is fixed. Its argument uses dependent random choice in a critical graph, splitting the fixed clique target into two parts. It supplies motivation for looking at finite common-neighborhood inequalities. Its fixed-`k` constants and thresholds do not permit replacing fixed `k` by `k=ℓ`; that would be an unsupported exchange of quantifiers.

Primary PDF: https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf

Fox–Sudakov's original dependent-random-choice survey is referenced there: *Random Structures & Algorithms* 38 (2011), 68–99.

The latest primary preprint located in this pass is Zhipeng Lu and Sichen Wang, *Retained-Set Descent for Diagonal Ramsey Numbers*, arXiv:2609.14525 (13 September 2026). Its abstract claims an eventual upper bound `R(k,k)≤3.69507^k` and an interval `[1.305,1.307]` for the optimal exponent attainable inside a specified finite derivation system. Its greatest-fixed-point characterization is about that proof system. It is not a convergence theorem for the actual sequence in Erdős 77. The complete formal certificates were not audited in this scouting pass.

Primary records:

- https://arxiv.org/abs/2609.14525
- https://sichenwang.com/publications/

Consequently, the older `3.7992` and `3.792` upper bounds should not be described as the latest known without qualification. This literature update has no bearing on the unresolved existence of the limit.

## 6. Recommended continuation

1. Formalize (7) only if root judges the finite inequality useful enough to justify the counting infrastructure. The proof can use finite uniform averaging and Bernoulli thinning; for rational `p`, a replicated finite sample space avoids measure theory.
2. If pursuing an exponential improvement, investigate actual critical-graph clique-census bounds needed for (9). Do not introduce them as assumptions in a purported full solution.
3. Keep the distinction between an optimized upper-bound proof system and the true Ramsey growth rate explicit. Neither an entropy optimization limit nor an asymptotic-spectrum construction automatically supplies the missing cross-scale relation for ordinary Ramsey numbers.

No Lean theorem or completed solution is claimed by this note.
