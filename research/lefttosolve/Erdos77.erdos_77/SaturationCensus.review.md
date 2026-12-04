# Review: saturation census and lopsided conflict concentration

Reviewer: fleet child pr_audit. Date: 2026-12-04.

Reviewed Lean source: `SaturationCensus.lean`, SHA-256 `646e20c7c3398378949724d9788068ea4f096f9e69b8d5acb65f14c1319c3198`.
No proof module was edited and no Lean process was started for this review.
The lopsided-lemma deduction below is a mathematical argument, not a Lean certificate.

## 1. SaturationCensus endpoint and hypothesis audit

No off-by-one defect or missing endpoint hypothesis was found.

- The forbidden size is `n+1`; the counted cliques have size `n`; the fair-bit threshold is `2^n`.
- Local nonextendability quantifies over every neighbor assignment `A : Finset V`. The returned extension retains every old edge. The universal hypothesis over every graph on `Option V` is stronger and legitimately supplies local nonextendability.
- The cardinal hypothesis is `R(n+1) <= |V|+1`. For an existing two-color avoider this places it at the critical order. The exact critical wrapper uses `Fin (R(n+1)-1)` and proves `1 <= R(n+1)` before canceling the natural subtraction.
- The extension corollaries require the strict census inequality `< 2^n`. Equality is not claimed sufficient for an extension.

| Parameter | Endpoint behavior |
|---|---|
| `n=0` | Avoiding a 1-clique forces the vertex type to be empty. Each color has the single empty 0-clique, so the sum is 2 and the bound is `1 <= 2`. Counting the two colors separately is intentional. The small-census extension premise is impossible here. |
| `n=1` | An actual critical graph has one vertex because `R(2)=2`. Each color has one singleton clique, so the bound `2 <= 2` is sharp. |
| `n>=2` | A set cannot be an n-clique in both colors, but the abstract cover argument does not require this disjointness. |

The existence theorem uses a positive forbidden size `n+1`; it is nonvacuous at `n=0` as well as at larger parameters.

## 2. Exact event family and conflict graph

Fix `n>=1`, a finite two-color graph avoiding monochromatic `K_(n+1)`, and assume that no one-vertex extension preserving the old edges remains an avoider. Let F and H be its red and blue n-clique families. Choose independent fair bits `(X_v)` for the new vertex's neighbor assignment.

For `S in F`, let `E_S` mean that all bits on S are 1. For `T in H`, let `E_T` mean that all bits on T are 0. Every event has probability

\[
p=2^{-n}.
\]

Use **color-labeled** event vertices, so a red and blue singleton on the same underlying vertex remain distinct events. Join opposite-color events exactly when their pin sets intersect. There are no same-color edges.

Local nonextendability says that these events cover every bit assignment. The desired local-lemma contradiction is therefore exactly the existence of an assignment avoiding all events.

## 3. Direct proof of the lopsided condition

For a red event E_S, define a forcing map that changes every bit in S to 1 and leaves all other bits unchanged. Applied to an unconditioned product sample, its output has precisely the conditional law given E_S.

For any event J that is not a neighbor of E_S:

- If J is red, forcing E_S can create J or preserve it, but cannot destroy it.
- If J is blue, its support is disjoint from S, so forcing E_S leaves it unchanged.

For any collection J of nonneighbors, write B for their simultaneous nonoccurrence. Pointwise, forcing E_S can only decrease the indicator of B. Hence

\[
\Pr(B\mid E_S)\le\Pr(B),
\qquad
\Pr(E_S\cap B)\le\Pr(E_S)\Pr(B).
\]

Whenever `Pr(B)>0`, Bayes' identity gives

\[
\Pr(E_S\mid B)\le\Pr(E_S)=2^{-n}.
\]

The same proof forces blue pins to 0. This proves the required lopsided dependency condition for arbitrary collections of nonneighbors, rather than merely pairwise correlations. The joint-probability formulation also covers `Pr(B)=0` without defining an improper conditional probability.

The forcing argument works for arbitrary independent Bernoulli biases in `(0,1)`; the numerical bound below uses fair bits.

## 4. Primary-source condition and the strict threshold

Scott and Sokal's Theorem 1.2 gives the lopsided local lemma with the conditional probability bounded by

\[
x_i\prod_{j\in\Gamma(i)}(1-x_j),\qquad 0\le x_i<1.
\]

Moser and Tardos, Section 6 and Theorem 6.1, give the product-variable formulation and explicitly identify conflict between elementary assignments as the relevant lopsided relation. These primary sources are listed below. The graph identification in Section 3 was also proved directly here.

Let D be the maximum conflict degree. If D=0, set every local-lemma parameter to p<1; the lemma gives a positive avoidance probability. Thus saturation forces `D>=1` when `n>=1`.

For `D>=1`, choose `x_i=1/(D+1)`. Since all event degrees are at most D, the lemma applies whenever

\[
2^{-n}\le\frac{D^D}{(D+1)^{D+1}}.
\]

Consequently saturation implies the **strict** necessary inequality

\[
2^{-n}>\frac{D^D}{(D+1)^{D+1}}. \tag{1}
\]

Since `(D/(D+1))^D > e^{-1}`, the simpler symmetric condition `e 2^{-n}(D+1) <= 1` is sufficient for an extension. Its contrapositive is

\[
\boxed{D>2^n/e-1.} \tag{2}
\]

Equality in the sufficient condition is included. Therefore the strict sign in (2) is warranted; the proposed non-strict lower bound was true but weaker. Because D is an integer, one can also record `D >= floor(2^n/e)`, together with `D>=1`.

## 5. Exact clause degree and vertex concentration

A red clique and blue clique have intersection of size at most one: two distinct common vertices would require their edge to have both colors.

Let `r_v` and `b_v` be the numbers of red and blue n-cliques through v. For each red n-clique S, the conflict degree is **exactly**

\[
\deg_\Gamma(S)=\sum_{v\in S}b_v. \tag{3}
\]

Each intersecting blue clique contributes once, at its unique intersection vertex. The corresponding formula for a blue clique uses the red incidence counts.

Choose an event of degree D. Since its support has n vertices, some vertex in its support belongs to at least `D/n` opposite-color n-cliques. Thus either

\[
\exists S\in F,\ v\in S:\quad b_v>(2^n/e-1)/n,
\]

or the color-swapped statement holds. This inference requires `n>=1`; it must not be appended without that hypothesis to the all-n Lean census theorem. An entirely integral formulation is that the selected vertex has at least `ceil(D/n)` opposite-color incident cliques.

## 6. What this gives the mixed-incidence argument

The same unique-intersection argument gives the exact global count

\[
|E(\Gamma)|=\sum_v r_v b_v.
\]

Therefore saturation yields

\[
\sum_v r_v b_v\ge D>2^n/e-1. \tag{4}
\]

An n-clique through v corresponds to an `(n-1)`-clique in the corresponding color neighborhood of v. Hence (4) is a lower bound for the already formalized q=1 mixed incidence at pin size `s=n-1`.

For the Ramsey parameter `k=n+1`, this is `s=k-2`, where the residual diagonal target is 2. It is a concrete concentration consequence and can improve mere vertex coverage when the graph order is below approximately `2^n/e`.

It does **not** give a positive density of vertices with large counts, simultaneous large counts in both colors at the same vertex, or lower bounds at arbitrary proportional pin sizes `s=theta k`. A single exceptional vertex and a single high-degree clause can satisfy the conclusion. Nor does it give the missing upper control on smaller clique censuses. Thus it does not yet supply the quantitative cross-scale comparison needed for Ramsey-root convergence.

## Primary references checked

1. Alexander D. Scott and Alan D. Sokal, *The Repulsive Lattice Gas, the Independent-Set Polynomial, and the Lovász Local Lemma*, author manuscript revised September 28, 2004, Theorem 1.2, printed page 7. Author-hosted PDF: https://people.maths.ox.ac.uk/scott/Papers/lovasz.pdf . The theorem states the conditional asymmetric lopsided criterion and its positive-probability conclusion.
2. Robin A. Moser and Gábor Tardos, *A constructive proof of the general Lovász Local Lemma*, arXiv:0903.0544v3, May 20, 2009, Section 6, printed pages 9–10, especially Theorem 6.1. Primary PDF: https://arxiv.org/pdf/0903.0544 . It defines elementary-event conflicts and proves the variable-assignment lopsided form.

Only the local-lemma statements are taken from these sources. The forcing proof, clique incidence identification, endpoint review, and saturation consequences above are the reviewed application. No literature novelty claim is made.
