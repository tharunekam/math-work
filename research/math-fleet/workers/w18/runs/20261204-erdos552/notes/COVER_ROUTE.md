# A concrete global permutation construction target for Erdős552(ii)

Date: 2026-12-04. Lane: w18. This file specifies an unproved construction
whose existence at all large integer parameters would disprove the root
conjecture. It does not assert that the construction exists.

## The sufficient graph family

For each sufficiently large integer q, seek a C4-free graph G_q with:

- q independent fibers, each containing q vertices;
- a perfect matching between every pair of distinct fibers;
- no other edges.

Equivalently, G_q is a q-fold graph cover of K_q. It has exactly q² vertices
and is regular of degree q−1. No distance-regularity, antipodality, triangle
condition, or vertex-transitivity is imposed.

### Why these square orders suffice for every order

Given a sufficiently large integer N, let q=ceil(√N). If N=q², simply use
G_q, with minimum degree q−1.

Otherwise (q−1)²<N<q², and

\[
1\le q^2-N\le2q-2.
\]

Delete exactly q²−N vertices from at most two fibers. This is possible
because the two fibers have 2q vertices in total. Every surviving vertex
has at most one neighbor in each deleted-from fiber, so it loses at most
two neighbors. The remaining induced graph is C4-free, has exactly N
vertices, and has minimum degree at least

\[
q-3=\lfloor\sqrt N\rfloor-2.
\]

The square case also meets this bound because q−1≥q−2. Thus the proposed
cover family implies the all-orders graph condition with c=2. The verified
`W18AllOrders.not_erdos552ii_iff_uniform_dense_graphs` would then give a
disproof, with an eventual real Ramsey lower bound stronger than
n+√n−3.

This construction has a useful feature absent from arbitrary dense graphs:
large deletions concentrated in a bounded number of fibers cost every
vertex only a bounded number of neighbors. It therefore interpolates
between consecutive *integer* square orders without the deletion penalty
for taking arbitrary induced subgraphs of a polarity graph.

## A bounded-gap set of cover parameters already suffices

The all-integer existence target can be weakened. Suppose there is a fixed
integer B≥0 and a set S of admissible cover parameters such that, for every
large integer m, S meets [m,m+B]. For an arbitrary large graph order N put
m=ceil(√N), choose q=m+b in S with 0≤b≤B, and delete t=q²−N vertices,
concentrating them in ceil(t/q) fibers. Every survivor loses at most that
many neighbors.

If N is not a square, N≥(m−1)²+1 and

\[
t\le(b+1)(2q-b-1)-1<2(b+1)q.
\]

Therefore ceil(t/q)≤2b+2 and

\[
\delta\ge q-1-(2b+2)
=m-b-3=\lfloor\sqrt N\rfloor-b-2
\ge\lfloor\sqrt N\rfloor-(B+2).
\]

If N=m², then t=b(2q-b). When b=0 no vertices are deleted; when b>0,
ceil(t/q)≤2b, and the stronger lower bound
δ≥m−b−1≥floor(√N)−B−1 follows. Hence the same uniform constant c=B+2
works in both cases. The verified all-orders equivalence would then yield
an eventual Ramsey lower bound with real deficit B+3.

This is a conditional implication only. Prime powers do not form a
bounded-gap set: for each desired interval length L, choose two distinct
primes for every position i, all these primes different, and impose
M+i≡0 modulo their product. The Chinese remainder theorem supplies
arbitrarily large intervals M+1,…,M+L in which every integer has two
distinct prime divisors. The same argument with a longer interval shows
that any fixed-width neighborhood of the prime powers still has
unbounded gaps. Consequently finitely many exceptional parameters,
including q=6, or constructions only a bounded distance from a prime
power, cannot by themselves complete this route.

## An exact permutation formulation

Let the fiber labels and coordinates both be {0,…,q−1}. For every ordered
pair of distinct fiber labels i,j choose a permutation π_ij of the q
coordinates. Join (i,x) to (j,π_ij(x)), and require

\[
\pi_{ji}=\pi_{ij}^{-1}.
\]

The graph is then automatically simple, symmetric and regular of degree q−1.
Its C4-freeness is equivalent to the following explicit condition:

\[
\boxed{\pi_{\ell i}\circ\pi_{k\ell}\circ\pi_{jk}\circ\pi_{ij}
\text{ has no fixed point whenever }i,j,k,\ell\text{ are distinct}.}
\]

Indeed, a four-cycle in a cover cannot project to a base walk with an
immediate backtrack. The matching property would then return to the same
lifted vertex, contradicting that the four-cycle has four distinct vertices.
Any length-four closed walk on a simple graph with no immediate backtrack
is a four-cycle on four distinct base vertices. The displayed composition
describes exactly whether its lift closes.

After relabeling the coordinates in individual fibers, one may arrange
π_0j=id for every j≠0. The conditions for base four-cycles containing zero
then say that π_jk∘π_ij has no fixed point for distinct nonzero i,j,k.
The cycles avoiding zero impose the remaining compatibility conditions.
These are the unresolved constraints; installing arbitrary matchings does
not satisfy them.

## Non-prime-power parameters are not ruled out by plane nonexistence

The desired cover structure should not be equated with a projective plane.
There is a concrete parameter q=6 example. Delete a vertex and its seven
neighbors from the Hoffman–Singleton graph. The remaining 42-vertex graph
is a six-fold cover of K_7, with girth at least five. Deleting one complete
fiber leaves a C4-free six-fold cover of K_6 on 36 vertices, regular of
degree five. No projective plane of order six exists, so such covers can
exist at a non-plane order.

Primary reference for the 42-vertex cover construction:
Chris D. Godsil, *Covers of Complete Graphs*, Advanced Studies in Pure
Mathematics 24 (1996), pp.137–163, section3, p.141,
[DOI 10.2969/aspm/02410137](https://doi.org/10.2969/aspm/02410137).
The deletion of one fiber and the interpolation implication above are
derived here from the matching definition.

This one exceptional example does not provide an infinite family, much
less covers for every sufficiently large q. It does show that a blanket
argument excluding the construction at all non-prime-power orders would
be incorrect.

## Relation to field-based constructions and the remaining gap

For a finite field of order q, label the fibers by field elements and use
the involutory matching π_ij(x)=ij−x. A projected four-cycle closes only if
(i−k)(j−ℓ)=0, which is impossible for four distinct fiber labels. Thus this
recovers a field-based q-fold cover of K_q.

Replacing the field by Z/qZ makes the alternating sum factorization survive,
but distinct nonzero differences can have product zero when q is composite.
The explicit affine recipe consequently fails in general. The all-q target
permits completely arbitrary inverse-paired permutations and is therefore
strictly broader than this field recipe.

The root-connected remaining lemma is:

> There is q₀ such that, for every integer q≥q₀, an inverse-paired array of
> q-coordinate permutations indexed by K_q exists in which all the
> displayed four-cycle compositions are fixed-point-free.

No proof of this lemma, no all-q algorithm, and no theorem ruling it out
has been established in this session. A finite search would be informative
only if it exposed a reproducible construction principle or a general
obstruction; isolated finite graphs would not settle552(ii).
