# Applicability audit: stability and completion at bounded minimum-degree loss

Date: 2026-12-04 UTC. Target: `Erdos552.erdos_552.parts.ii` (w18).

## Finding

I did not locate a primary-source stability or completion theorem that applies
directly to all C4-free graphs with minimum degree at least `sqrt(N)-C`, for
an arbitrary fixed C, merely from the resulting bounded degree spread.
The strongest relevant statements inspected require additional complete-line,
pair-coverage, parallelism, or much tighter edge-count hypotheses. This is a
documented applicability gap in the inspected literature, not a claim that no
such theorem exists anywhere.

The exact root-range calculation remains the one in
`REGULARITY_AND_SPECTRAL_NOTES.md`: at the proposed bound,
`r=N-d(d-1)-1` is proportional to d with coefficient about `2c+2` or larger.
No regularity or bipartite-defect hypothesis has been added to that problem.

## Primary sources inspected and exact missing hypotheses

### A. He--Ma--Yang: strong graph stability

J. He, J. Ma, T. Yang, *Some Exact Results on 4-Cycles: Stability and
Supersaturation*, CSIAM Transactions on Applied Mathematics 4 (2023), 74--128,
Theorem 1.3 and concluding remarks.

- [Journal page](https://www.global-sci.com/csiam-am/article/view/7823)
- [Complete paper](https://www.global-sci.com/galley-file/15580?download=1)

For sufficiently large even q, the theorem embeds a C4-free graph on exactly
`q^2+q+1` vertices into a unique polarity graph when its edge count is at
least `q(q+1)^2/2 - q/2 + o(q)`. Its conclusion is strong containment, obtained
by adding edges. The authors explicitly raise weaker edit-distance stability
under a substantially lower edge-count assumption as a further question.

Here is the quantitative mismatch, calculated independently. Put
`N=q^2+q+1` and suppose only `delta(G)>=q-K`, with fixed K>=0. The guaranteed
edge lower bound is `(q-K)N/2`. Its distance below the polarity benchmark is
exactly

    q(q+1)^2/2 - (q-K)(q^2+q+1)/2
      = ((K+1)q^2 + Kq + K)/2.

This is quadratic in q even when K=0. The stability theorem permits a deficit
only linear in q. Equivalently, its edge hypothesis forces average degree
`q+1-O(1/q)`, while the minimum-degree assumption does not force the average
degree above `q-K`. A maximum-degree bound `q+O(K)` is not a lower bound on
the average and does not repair this mismatch.

### B. Metsch completion as used in a primary research paper

G. Damásdi, T. Héger, T. Szőnyi, *The Zarankiewicz problem, cages, and
geometries*, Result 3.9 (Metsch) and Lemma 3.10.

- [Complete author/repository paper](https://real.mtak.hu/13977/1/DHSzFIN.pdf)

The precise applicable form is: for q>=15, an incidence structure on exactly
`q^2+q+1` points, with at least `q^2+2` lines, every line of size at least
`q+1`, and every pair of lines intersecting in at most one point, embeds in a
projective plane of order q. In fact its lines then all have size `q+1`.

The neighborhoods of our graph satisfy the intersection condition. They do
not satisfy the full-line condition at an ambient order q near sqrt(N).
Choosing q=d-1 makes the minimum line size correct but makes the required
point set too small by r=Theta(d). Merely deleting those r points cannot in
general leave enough full lines; Section 2 below quantifies this obstruction
using only the degree budgets already obtained.

### C. Recent partial-affine completion

C. Grace, K. Metsch, G. Van de Voorde, *A Completion Result for Partial Affine
and Inversive Spaces*, arXiv:2505.23995v2 (24 November 2025).

- [Primary full text](https://arxiv.org/html/2505.23995v2)

One stated theorem completes a partial affine plane on exactly q^2 points
with exact q-point lines, more than `q^2-sqrt(q)` lines, and parallelism an
equivalence relation, for q>=19. A further version for q>=49 changes the line
threshold under an additional condition excluding uncovered points. These
results improve older completion bounds but retain the exact line-size and
parallelism hypotheses.

Neither holds automatically for graph neighborhoods. Bounded line-size
variation is not exact line size, and pairwise disjointness of neighborhoods
need not be transitive. Proving transitivity would require the zero-codegree
relation on the selected lines to be a disjoint union of cliques, a substantial
structural statement absent from the minimum-degree assumption.

### D. Finite-linear-space embeddings do not bypass missing pairs

A. Beutelspacher and K. Metsch, *Embedding finite linear spaces in projective
planes, II*, Discrete Mathematics 66 (1987), 219--230.

- [Publisher abstract and bibliographic record](https://www.sciencedirect.com/science/article/pii/0012365X87900987)

The publisher abstract describes an embedding result for finite linear spaces
with bounded maximum point degree and sufficiently large line sizes. The full
paper was not accessible in this search, so no unverified numerical threshold
is attributed to it here.

Our neighborhood system is only a partial linear space: zero-codegree pairs
are not covered by any line. Completing it by adding a two-point line for each
missing pair does produce a linear space, but introduces lines of size two
and may introduce many new lines through each point. Thus it does not verify
the cited large-line hypothesis. Replacing these two-point lines by large
compatible lines is precisely an additional construction problem.

### E. The analogous bipartite Ramsey literature also assumes an embedding

I. Hatala, T. Héger, S. Mattheus, *New values for the bipartite Ramsey number
of the four-cycle versus stars*, Discrete Mathematics 344 (2021), 112320,
discussion preceding Lemma 3.3.

- [Published paper in the authors' institutional repository](https://cris.vub.be/ws/files/67636211/New_values_for_the_bipartite_Ramsey_number_of_the_four_cycle_versus_stars.pdf)

Its marginal-set method starts with an actual projective-plane embedding.
The paper distinguishes that condition from arbitrary C4-free bipartite
graphs, which give only partial linear spaces, and explicitly discusses the
general finite-plane embedding obstacle. Its geometric stability results
therefore do not by themselves supply the missing embedding here.

The bipartite double of our graph preserves the incidence/codegree viewpoint,
but it does not establish the missing geometric hypotheses.

## 2. Quantitative obstruction to extracting complete lines by deletion

This section is an independent paper derivation, not an imported theorem and
not yet a Lean formalization. It shows why the Metsch theorem cannot simply
be applied after deleting the excess points and discarding a few bad rows.

Assume G is C4-free on

    N=d(d-1)+1+r,

with d>=2, minimum degree at least d, and maximum degree at most d+k. Let
e(v)=degree(v)-d. The new degree-budget lemma gives

    (2d-1) sum_v e(v) <= N r.

Choose any r-element set T of points to delete. The remaining point set then
has exactly `d(d-1)+1`, the projective-plane parameter for order q=d-1. Put

    a(v)=|N_G(v) intersect T|,
    B={v : a(v)>e(v)}.

A row in B has fewer than d remaining neighbors, so it cannot serve as a line
in the Metsch structure of order d-1, even after arbitrary edge deletions.
Let I=sum_v a(v). Counting incidences at the deleted points gives

    r d <= I <= r(d+k).

Every pair of points in T has at most one common neighbor. Therefore

    sum_v a(v)(a(v)-1) <= r(r-1),
    sum_v a(v)^2 <= r(d+k+r-1).

The total positive loss below the desired line size satisfies

    L := sum_v max(a(v)-e(v),0)
       >= I - sum_v e(v)
       >= r d - N r/(2d-1)
        = r(d^2-1-r)/(2d-1).

For 0<r<d^2-1, Cauchy--Schwarz on B now yields

    L^2 <= |B| sum_v a(v)^2,

and consequently the exact bound

    |B| >= r(d^2-1-r)^2 / ((2d-1)^2(d+k+r-1)).

When r=C d+O(1), for a fixed C>0, and k=O(1), this is

    |B| >= (C/(4(C+1))+o(1)) d^2.

Thus every choice of the r deleted points makes a positive fraction of all
neighborhoods too short. To retain the `q^2+2=d^2-2d+3` full lines required
by Metsch, however, one may discard at most

    N-(d^2-2d+3) = r+d-2 = O(d)

rows. The two bounds are incompatible for sufficiently large d.

This is an obstruction to that specific reduction, not to the original
graph. It allows neither adding new incidences nor changing the target plane
order. Those operations may help, but require a new theorem controlling the
intersection condition during completion.

## 3. The precise remaining theorem would be substantially stronger

A sufficient new structural route would need to turn every C4-free graph
with minimum degree `sqrt(N)-C` into a compatible plane-like incidence system
at order `sqrt(N)+O_C(1)`, or derive an arithmetic obstruction directly from
the incomplete system. It must permit both variable neighborhood sizes and
the missing common-neighbor pairs. The inspected completion theorems do not
carry out either repair merely from a bounded degree spread.

Even a finite-plane embedding would require care in this graph problem:
the incidence correspondence should retain the symmetric point/line
identification needed for a polarity argument. A generic embedding of an
incidence structure need not provide that compatibility automatically.

Search false positives rejected: results called “C4-free” that exclude only
induced four-cycles; dense minimum-degree stability for nonbipartite forbidden
graphs; and exact finite Ramsey computations. None supplies the asserted
non-induced-C4 asymptotic completion.

No theorem in this audit proves or disproves Erdős 552(ii).
