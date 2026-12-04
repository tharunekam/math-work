# Regular group covers: exact constraints and finite obstructions

Date: 2026-12-04. Lane: w18. The results here are paper deductions and
reproducible bounded computations, not Lean-certified results. They do
not prove or disprove Erdős 552(ii).

**Main result.** Complete finite searches found no regular 10-fold
C4-free cover of K₁₀, for either possible deck group of order 10. The
same obstruction holds for regular 7-fold covers of K₇. Regularity here
means that one group acts regularly on each fiber by covering
transformations. It does not merely mean that all graph degrees are
equal: every cover considered in this project has constant degree.
Neither result excludes covers with arbitrary matching permutations.

## 1. Exact regular-voltage criterion

Let G be any finite group of order q. A regular group lift of K_q can be
described by directed labels g_ij∈G on i≠j, satisfying
g_ji=g_ij⁻¹. The fiber over i is {i}×G, and the matching is

\[
(i,x)\longleftrightarrow(j,xg_{ij}).
\]

The reverse label is forced by undirectedness. Common left multiplication
is a regular group of covering transformations. Conversely, on a cover
with a deck group acting regularly on each fiber, choose one origin
per fiber. Its image under each matching determines g_ij, and equivariance
with deck transformations gives the displayed representation. The
standard use of voltage assignments for regular covers is also stated by
Pan, Huang, Xu and Ding, *On cyclic regular covers of complete graphs of
small order*, [DOI 10.1016/j.disc.2014.04.023](https://doi.org/10.1016/j.disc.2014.04.023).
Their symmetry classifications concern edge- or arc-transitive graphs;
the computations below impose neither condition.

A four-cycle cannot immediately go back along a matching without
returning to the same vertex. Thus a simple four-cycle uses distinct
base indices. It closes precisely when

\[
g_{ij}g_{jk}g_{kl}g_{li}=1. \tag{1}
\]

Right multiplication by a nonidentity element has no fixed point, so
this test remains exact for nonabelian groups. Equivalently, for each
ordered pair i≠j, the q−2 two-path products

\[
g_{ik}g_{kj}\qquad(k\notin\{i,j\}) \tag{2}
\]

are pairwise distinct. In the residual matrix R for the general cover,
every off-diagonal block here is the sum of the two right translations
by the two elements of G missing from (2). No diagonal completion is
assumed.

For abelian G in additive notation these matchings are x↦x+a_ij with
a_ji=−a_ij. They are different from the symmetric reflection scheme
x↦a_ij−x, a_ji=a_ij, except in exponent two. The earlier exhaustive
reflection search cannot be reused as a translation nonexistence result.

## 2. Lossless normalization and two independent algorithms

1. Choose fiber 0 as a root and relabel coordinates separately in every
   fiber so that all g_0j=1. Algebraically, the gauge change is
   g'_ij=h_i⁻¹g_ij h_j. Taking h_0=1, h_j=g_0j⁻¹ produces the required
   normalized star. In (1), such a change conjugates the cycle product
   and preserves whether it is the identity.
2. Distinguish core fiber 1. Its q−2 entries g_1j with j≥2 must be
   distinct: if g_1j=g_1k, the cycle 0,j,1,k has identity voltage.
   Relabel the fibers 2,…,q−1 to sort this row using any fixed ordering
   of G. It is then enough to enumerate all binom(q,2) choices for the
   two missing group elements. There is no assumption that a particular
   group value appears; a uniform shift of all internal labels need not
   preserve (1).
3. Each remaining unoriented core edge receives an arbitrary group
   element; its reverse receives the inverse. A branch is rejected
   only when the candidate would force a forbidden four-cycle. The
   shortest candidate list is tried first, a choice of search order
   that does not remove solutions.

The Python implementation `regular_voltages.py` tests (1) directly:
adding label z on i→j is forbidden precisely when a distinct path
j→k→l→i already has product z⁻¹. Its original source is frozen at
SHA256 `5fbfec53f97e39d452785316882796f2c5d3154407b7055261c76c8c9ea9d378`.
The separate `regular_voltages_group_cases.py` adds dihedral cases and
an explicit F₈ positive control without changing that source.

The independent C++ program `regular_voltages_fast.cpp` maintains (2)
incrementally. Adding i→j of value z creates products z·g_jk and
z⁻¹·g_ik for each available adjacent edge. It rejects an already present
product for the corresponding ordered pair and records inverses in the
reverse ordered pair. Backtracking removes exactly the entries added.
The two implementations also use different variable tie-breaking, so
their node counts need not coincide.

All reported positive arrays were further checked by constructing every
vertex neighborhood, testing adjacency symmetry and degree, and taking
the maximum intersection size over every pair of distinct vertices.
Maximum codegree one directly proves C4-freeness for that finite graph.
This check is independent of the search pruning logic. The fast-checker
positive results are in `regular_voltages_fast_positive_validation.json`.

## 3. Results

Here Dₙ denotes the dihedral group of **order n**. The C++ runs had a
40-second and 100-million-node limit per instance; all table entries are
completed before either limit. No timeout is treated as nonexistence.

| q | Deck group | Result | Completed rows / total | C++ nodes | Additional evidence |
|---:|:---|:---|---:|---:|:---|
| 5 | C₅ | Found | 0 / 10 before witness | 4 | 25 vertices, degree 4, max codegree 1 |
| 6 | C₆ | Found (Python) | 0 / 15 before witness | — | 36 vertices, degree 5, max codegree 1 |
| 6 | S₃≅D₆ | Found | 3 / 15 before witness | 101 | Explicit Python S₃ and C++ D₆ witnesses, both validated |
| 7 | C₇ | Exhausted | 21 / 21 | 4,314 | Python independently exhausted 4,294 nodes |
| 8 | C₈ | Exhausted | 28 / 28 | 34,680 | Python independently exhausted 34,820 nodes |
| 8 | D₈ | Exhausted | 28 / 28 | 30,764 | Python independently exhausted 30,771 nodes |
| 8 | C₂³ | Found | 0 / 28 before witness | 43 | C++ search and explicit F₈ construction each validated |
| 10 | C₁₀ | Exhausted | 45 / 45 | 4,185,553 | 19.74 s; Python stopped at its separate 30 s limit |
| 10 | D₁₀ | Exhausted | 45 / 45 | 4,029,413 | 14.30 s; Python stopped at its separate 35 s limit |

The partial Python q=10 receipts are retained as originally produced;
they say `UNKNOWN_LIMIT`. The complete q=10 results come from the C++
checker. They are finite computed exclusions. These results have not
been converted into a Lean proof or independently checkable SAT proof
certificates.

Every group of order seven is cyclic. For order ten, Sylow gives a
unique normal subgroup of order five. An involution outside it acts on
that C₅ by an automorphism of order dividing two, namely identity or
inversion. These cases give C₁₀ and D₁₀, respectively. Thus the q=7 and
q=10 exclusions cover all regular deck groups of their respective orders.
At q=7 the known field reflection example exists, explicitly separating
general permutation covers from the regular-deck assumption. At q=8 the
positive C₂³ control separates group-specific nonexistence from failure
of the graph-cover parameters themselves.

To reproduce the principal q=10 checks from this directory:

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror regular_voltages_fast.cpp -o /tmp/w18_regular_voltages_fast
/tmp/w18_regular_voltages_fast cyclic 10 40000 100000000 regular_voltages_fast_cyclic_10.json
/tmp/w18_regular_voltages_fast dihedral 10 40000 100000000 regular_voltages_fast_dihedral_10.json
```

The file names `regular_voltages_*_q.json` in this directory distinguish
the group, q, and implementation. The Python receipts include their
source hashes. CPU speed affects wall time; on a slower host, enlarge
the time limit while retaining the same exhaustive enumeration.

## 4. Triangle flux and the two missing elements in an abelian lift

For arbitrary G, identity-voltage base triangles form a partial Steiner
triple system: two such triangles sharing an edge would give two
distinct two-paths with the same product, contradicting (2). Each
identity-voltage triangle lifts to q triangles, while the others lift to
none. In particular, the total triangle count is q times the number of
identity-voltage base triangles.

Suppose now that G is abelian, written additively, and define

\[
r_i=\sum_{k\ne i}a_{ik},\qquad P=\sum_{x\in G}x.
\]

The oriented triangle fluxes for fixed i,j are

\[
b_k=a_{ik}+a_{kj}-a_{ij}\quad(k\ne i,j).
\]

These q−2 fluxes are distinct by (2). Their sum is r_i−r_j:
the contribution from the two restricted row sums is
r_i−r_j−2a_ij, and subtracting (q−2)a_ij leaves r_i−r_j−q a_ij.
The last term vanishes because |G|=q. Thus if u,v are the two distinct
missing fluxes, then

\[
\boxed{u+v=P-r_i+r_j.} \tag{3}
\]

When r_i−r_j=P, the two missing elements sum to zero. They cannot
include zero because they are distinct. Consequently zero is among
the triangle fluxes: edge ij lies in a unique identity-voltage base
triangle. This is a structural condition; by itself it does not produce
a contradiction for arbitrary row-sum multiplicities.

There is a stronger consequence over C₂^a, a≥2. Here P=0, and two
distinct group elements cannot sum to zero. Formula (3) therefore
precludes r_i=r_j for any distinct i,j. The q row sums permute the
entire group and can be used to label the q fibers canonically up to a
common translation: a gauge change shifts all r_i by the same group
element. This condition is compatible with the known field family.

For any nontrivial complex character χ of an abelian G, form the
Hermitian matrix M with off-diagonal entries χ(a_ij) and zero diagonal.
Then (M²)_ii=q−1. For i≠j, writing e,f for the two group elements
missing from the *unshifted* two-path sums a_ik+a_kj gives
(M²)_ij=−χ(e)−χ(f), since the complete character sum is zero.
These are the character components of the two-permutation residual.
Equations (2) and (3) concern related but different missing pairs:
u=e−a_ij and v=f−a_ij.

## 5. A field determinant ansatz is too sparse

One natural way to guarantee skew labels is to choose m **distinct**
points p_i∈F_Q² and set a_ij=det(p_i,p_j) in the additive field group.
For four distinct indices the cycle voltage is

\[
a_{ij}+a_{jk}+a_{kl}+a_{li}
  =\det(p_i-p_k,p_j-p_l).
\]

Thus no two disjoint chords may be parallel. Fix a direction. If two
distinct parallel lines each contained a selected pair, then their
chords would be disjoint, which is forbidden. The unique line possibly
containing multiple selected points contains at most three: four
points on it would supply two disjoint parallel chords. Therefore in
each of the Q+1 directions at most binom(3,2)=3 selected pairs occur.
Counting pairs gives the explicit obstruction

\[
\binom m2\le 3(Q+1).
\]

In particular m=O(√Q) cannot give m=Q−O(1), as would be needed with Q
as the fiber size. For exact m=Q it already fails for every Q≥8. This
rules out this planar alternating-bilinear construction, including
vertex-gauge modifications of it. It does not rule out higher-rank
alternating forms or other label functions.

## 6. Scope of the group-action route

A group acting sharply **twice** transitively on q points is an extra
hypothesis, different from a regular deck group or a sharply transitive
set of permutations not closed under composition. For a finite sharply
2-transitive group the degree is a prime power; see Grundhöfer and
Hering, *Finite nearfields classified, again*, Journal of Group Theory
20 (2017), [DOI 10.1515/jgth-2017-0004](https://doi.org/10.1515/jgth-2017-0004),
the classification immediately following Theorem 2.4. Thus requiring a
sharply 2-transitive group on the fibers cannot itself provide new
non-prime-power parameter values, let alone an eventually bounded-gap
set. This theorem says nothing about arbitrary sharply transitive sets,
or about general permutations satisfying only (1)'s fixed-point-free
analogue.

The finite q=7 and q=10 obstructions rule out an all-q regular-deck
construction but not one for all sufficiently large q, a bounded-gap
set, or the unstructured matching construction. No existence mechanism
for such a set has been found here. No change was made to the previously
verified Lean helper modules.

**Independent review.** The Counting agent audited the C++ source,
including noncommutative product orientation, the inverse entries,
incremental uniqueness and XOR backtracking, root-star gauge, sorted
row normalization, completeness of the missing-pair enumeration, and
the distinction between exhausted and bounded-out searches. The reviewer
found no pruning gap and agreed with the regular-deck-only q=10 scope.
