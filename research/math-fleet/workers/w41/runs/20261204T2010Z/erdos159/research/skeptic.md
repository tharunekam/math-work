# Erdős 159: independent exchange audit and obstruction checks

## Scope and current conclusion

This note checks supporting graph-theoretic statements for the exact root
[Erdos159.erdos_159](https://lefttosolve.com/p/Erdos159.erdos_159). The target is a
fixed positive improvement in the exponent of R(C4, K_n), uniformly for all n.
The full prior agent brief was consulted, including its warning that local
sparsity and the existing degree/triangle splits do not establish that result.

The basic private-neighbour argument is correct. A more precise charging
argument gives a power improvement for a restricted class of maximum
independent sets. It leaves an explicit term for vertices having no external
private neighbour. That term has not been controlled in the difficult general
case. No proof or disproof of the parent conjecture, new official acceptance,
or Lean compilation is asserted by this note.

The finite checks are reproducible in
[skeptic_exhaustive.py](skeptic_exhaustive.py), with results in
[skeptic_exhaustive_results.json](skeptic_exhaustive_results.json). Their role is
to test the exact supporting claims and identify invalid extensions.

## 1. Maximum is essential; maximal is insufficient

Let G be a finite simple graph with no C4 as a subgraph. Triangles are allowed.
Let I be a **maximum** independent set, a = |I|, and N = |V(G)|.

For each x outside I, write S(x) = N_G(x) intersect I. Maximality already implies
S(x) is nonempty. For each v in I, define the external private fibre

    P_v = {x outside I : S(x) = {v}}.

If distinct x,y in P_v were nonadjacent, replacing v in I by x,y would produce
an independent set of size a+1. Thus P_v is a clique. This uses maximum, not
merely maximal, independent sets.

Moreover |P_v| ≤ 2. Three private vertices would form a clique together with v;
the four distinct vertices contain a C4. In a triangle-free graph |P_v| ≤ 1.

**Concrete counterexample to weakening the hypothesis.** In the star K1,3 the
one-vertex set consisting of the centre is maximal, its three leaves are one
private fibre, and that fibre is independent. The proposed bound N ≤ 3|I| +
choose(|I|,2) fails for this maximal set: 4 > 3.

## 2. Exact pair budget and the elementary bound

For any two distinct vertices u,v in I, at most one outside vertex is adjacent
to both. Two such outside vertices x,y would give the cycle u-x-v-y-u.

Consequently

    sum_{x outside I} choose(|S(x)|,2) ≤ choose(a,2).

This is stronger than simply choosing a pair from each trace of size at least
two: all pairs contributed by different traces are disjoint. Let Q consist of
the outside vertices whose trace has size at least two. Then

    |Q| ≤ choose(a,2),
    N = a + sum_v |P_v| + |Q| ≤ 3a + choose(a,2).

In the triangle-free case the coefficient 3 improves to 2. Neither conclusion
improves the asymptotic square-root exponent for independence.

## 3. A sharper charging lemma with an explicit exceptional term

Partition I into J and Z, where J consists of roots with a nonempty private
fibre, and Z consists of roots with no external private neighbour. Write

    r = |J|, b = |Z|, a = r+b,
    s = number of fibres of size 1,
    t = number of fibres of size 2.

Thus r=s+t and the total number of private vertices is s+2t.

Choose one representative p_v from each nonempty P_v. Let R={p_v : v in J}
and let H be the graph induced by R. These representatives are distinct,
because their traces in I are distinct. In particular |R|=r and H is C4-free.

Let Q_J consist of the x in Q satisfying S(x) subset J. Then

    |Q_J| ≤ s + e(H).                                      (A)

Here is a complete charging proof.

### Vertex charges

First consider x in Q_J adjacent to at least one representative p_v with
v in S(x). Charge x to one such v.

Such a fibre must have size one. If its other vertex were p'_v, then the four
distinct vertices x,p_v,p'_v,v would form the cycle

    x - p_v - p'_v - v - x.

The edge p_v-p'_v exists because the fibre is a clique.

A singleton root receives at most one charge. If distinct x,y were charged to
v, both would be adjacent to v and p_v, producing the cycle

    x - v - y - p_v - x.

All four vertices are distinct: v belongs to I, p_v has trace of size one,
and x,y have traces of size at least two. There are therefore at most s
vertices of this first kind.

### Edge charges

Now consider x in Q_J with no adjacency to any representative p_v for
v in S(x).

The representatives indexed by S(x) cannot form an independent set. If they
did, replace S(x) in I by those representatives and x. This would be an
independent set of size a+1:

- Every remaining old vertex of I lies outside S(x), so is nonadjacent to x.
- A representative p_v has v as its unique neighbour in the original I, and
  that v has been removed.
- The chosen representatives are pairwise nonadjacent by the supposition.
- The present case excludes edges between x and these representatives.
- The representatives and x are distinct because x has at least two
  neighbours in I.

Choose an edge p_u-p_v among those representatives and charge x to it.
A fixed edge receives at most one charge: two recipients would both have u,v
in their traces and would create a C4. Thus this second kind has size at most
e(H), proving (A).

The two types of charges are separate categories. A vertex whose trace uses
one singleton fibre and one paired fibre already belongs to Q_J; adding it
again to |Q_J| would be double counting.

### The global inequality

Every vertex in Q outside Q_J has a neighbour in Z. Choosing one such
incidence gives

    |Q minus Q_J| ≤ sum_{z in Z} d_G(z).

Combining this estimate, (A), and the exact fibre counts yields

    N ≤ a + (s+2t) + (s+e(H)) + sum_{z in Z} d_G(z)
      = a + 2r + e(H) + sum_{z in Z} d_G(z).                (B)

This is a genuine global inequality under the stated hypotheses.

If G is triangle-free, t=0. The vertex-charge case is also impossible:
x-v-p_v-x would be a triangle. Therefore

    |Q_J| ≤ e(H),
    N ≤ a + r + e(H) + sum_{z in Z} d_G(z).                 (C)

## 4. What this proves, and where it stops

A C4-free graph on r≥1 vertices with e edges satisfies

    e ≤ (r/4) (1 + sqrt(4r-3)) =: phi(r),

and define phi(0)=0. This follows directly by counting length-two paths:

    sum_v choose(d(v),2) ≤ choose(r,2),
    sum_v d(v)^2 ≤ r(r-1)+2e,
    4e^2 ≤ r sum_v d(v)^2 ≤ r^2(r-1)+2re.

Solving the quadratic inequality gives the displayed bound.

If **every vertex of I has an external private neighbour**, then Z is empty
and (B) proves

    N ≤ 3a + phi(a) ≤ 4 a^(3/2),  for a≥1.

Hence a ≥ (N/4)^(2/3) for this restricted class. In the triangle-free subclass,
(C) gives N ≤ 2a+phi(a) ≤ 3a^(3/2).

The missing hypothesis is substantial. The induced neighbourhood of any
vertex in a C4-free graph has maximum degree at most one: a path of length
two inside it would form a C4 with the central vertex. Hence d_G(v) ≤ 2a.
For triangle-free G, its whole neighbourhood is independent, giving d_G(v)≤a.
Thus the unconditional versions of (B) and (C) are

    N ≤ 3a - 2b + phi(a-b) + 2ab,
    N ≤ 2a - b + phi(a-b) + ab       [triangle-free].

When b is proportional to a, the exceptional term is quadratic. It is exactly
large enough to lose the desired fixed power improvement. An appropriate
sublinear control on b in a difficult hypothetical counterexample, or a
different argument for the zero-private portion, would be a new missing
ingredient. None is established here.

It is **false** that every C4-free graph has a maximum independent set with
few zero-private vertices. For every a≥3, the connected even cycle C_(2a)
has exactly the two alternating maximum independent sets. Every outside
vertex has two neighbours in either set, so b=a for every maximum choice.
These graphs already have linear-size independent sets and do not disprove
Erdős 159. They do refute the proposed unconditional private-neighbour
property, even in connected graphs of minimum degree two.

The Petersen graph provides a small regular example relevant to pair counts:
it has N=10, a=4, and every outside vertex has exactly two I-neighbours for
every maximum I. All six pairs of I occur as traces. Thus b=a and the
auxiliary graph of size-two traces is K4, containing a C4. One cannot assume
this auxiliary graph inherits C4-freeness from G.

## 5. Two- and three-element exchange constraints

The following refinements are valid but do not remove the zero-private term.

1. A vertex with trace {u,v} cannot have |P_u|=|P_v|=2. It is adjacent to none
   of the four private vertices, by the cycle used in the vertex-charge
   argument. Between the two private pairs there is at most one cross-edge.
   Two cross-edges sharing an endpoint would give a common neighbour of a
   private pair and a C4 with its root; two disjoint cross-edges would give a
   C4 using the two pair edges. Therefore a nonadjacent representative from
   each pair exists, and these two representatives together with x replace
   u,v and augment I.

2. If x has trace {u,v}, |P_u|=2, and |P_v|=1, then x must be adjacent to the
   unique private vertex at v. Otherwise a private vertex at u nonadjacent to
   that vertex exists, and the same three-for-two replacement works.
   Consequently each singleton root supports at most one such mixed trace.
   This follows from the same injective singleton charge as above.

3. A trace of size three cannot have three paired private fibres. Between
   each two pairs there is at most one cross-edge. There are eight choices of
   one representative per pair; each of at most three cross-edges prohibits
   only two choices. At most six choices are prohibited, so an independent
   transversal exists. The trace vertex is nonadjacent to all private
   vertices of its three roots and augments I with that transversal.

For four pairs the script checks all 15,625 cross-edge patterns. Exactly
6,841 satisfy the C4-free and no-common-neighbour conditions of private
pairs; all 6,841 have an independent transversal. This is finite
computational evidence, not a Lean-certified classification in this packet.

The inference that arbitrarily many nonempty private fibres admit a
simultaneous independent transversal is false. The next construction gives
an exact obstruction at five pairs.

## 6. Explicit five-pair obstruction

Use the Petersen graph P as the Kneser graph KG(5,2): its ten vertices are the
two-element subsets of {1,2,3,4,5}; two vertices are adjacent when disjoint.

It is triangle-free, since three disjoint pairs would require six elements.
It is C4-free: distinct pairs have at most one two-element subset disjoint
from both. Its independence number is four. A pairwise-intersecting family
of pairs either has a common element and size at most four, or contains
ab,ac,bc and then has size at most three.

The following five disjoint edges form a perfect matching of P:

    (12,34), (13,25), (14,35), (15,24), (23,45).

For each matching edge add a root v_i adjacent to its two endpoints. The
five roots form I. Add one more vertex x adjacent to all five roots and
to no private vertex. The graph has sixteen vertices.

This graph is C4-free:

- A C4 inside P is impossible.
- A C4 with just one root and otherwise in P would give a common neighbour
  of the matching-edge endpoints, hence a triangle in P.
- Distinct roots have disjoint private pairs, so two roots cannot belong to
  a C4 not involving x.
- A C4 involving x would need a private vertex adjacent to two distinct
  roots, which does not exist.

Every root has its two matching endpoints as its private fibre. The five
triangles consisting of a root and its private pair partition the fifteen
vertices other than x, so an independent set avoiding x has size at most
five. An independent set containing x avoids all roots and contains at most
four vertices of P, hence again has size at most five. I itself has size
five, so it is maximum.

Thus x has a trace of size five whose private pairs admit no independent
transversal: P has independence number only four. This is not a
counterexample to (A) or (B); the edge-charging proof deliberately does not
assume such a transversal.

## 7. Independent check of the root's weighted support inequality

Let B=V(G) minus I and k(w)=|N_G(w) intersect I|. For each v in B, the supports
N_G(w) intersect I as w ranges over N_G(v) intersect B are pairwise disjoint.
If two distinct such neighbours w,w' shared i in I, then

    v - w - i - w' - v

would be a C4. It follows that

    sum_{w in N_G(v) intersect B} k(w) ≤ a,
    sum_{w in B} k(w) d_B(w) ≤ a |B|.                      (D)

The second identity follows by summing the first and interchanging the two
finite sums. In fact (D) uses only the partition I,B and C4-freeness, not the
maximality or maximum property of I.

The inequality is correct and is checked by the script. On its own it is
compatible with the difficult parameter scales: for N approximately q^2,
a approximately q log q, outside degrees approximately q, and traces of
size approximately log q, the left side of the local bound is approximately
q log q, the same size as a. The pair budget is also compatible, with
N times (log q)^2 approximately a^2. This parameter calculation constructs
no actual counterexample; it explains why a contradiction does not follow
from these two counts alone.

## 8. Exhaustive-check coverage and interpretation

The generator constructs every labelled C4-free graph by successive vertex
extensions. A proposed new neighbourhood is allowed exactly when no two of
its vertices already have a common neighbour. This excludes precisely a
C4 containing the new vertex, and each labelled graph has a unique sequence
of induced prefixes.

For every generated graph the script enumerates **all** maximum independent
sets and checks the fibre bounds, pair budget, representative charging,
global inequalities, two/three-root exchange restrictions, and (D).

The complete 1-through-7-vertex enumeration contains:

| Vertices | Labelled C4-free graphs | Maximum independent sets checked |
| --- | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 2 | 3 |
| 3 | 8 | 13 |
| 4 | 54 | 113 |
| 5 | 548 | 1,306 |
| 6 | 7,984 | 21,877 |
| 7 | 163,440 | 537,517 |
| Total | 172,037 | 560,830 |

The script also checks the Petersen and sixteen-vertex constructions
explicitly and records the maximal-versus-maximum star counterexample.
For C5 the triangle-free representative bound is sharp:
N = 2a+e(H) = 2·2+1 = 5.

These finite checks support the elementary arguments. They neither prove
an asymptotic theorem from small cases nor replace Lean verification.

## 9. What the full proof still needs

The previous brief's difficulty remains: an arbitrary C4-free graph may have
large zero-private portions in every maximum independent set, and no argument
here extracts a fixed power gain in that situation. Neither the five-pair
obstruction nor the even-cycle family disproves the original Ramsey
conjecture. They constrain what a valid continuation can assume.

A useful next formalization target is the exact charge injection and (B),
with the exceptional sum retained in the theorem statement. Its output must
remain labelled as supporting research. Dropping that sum, assuming the
auxiliary trace graph is C4-free, replacing maximum by maximal, or inferring
a universal private transversal would make the argument invalid.

## 10. Required disjointness in a generic swap API

A reusable replacement lemma must require that the extra vertex q is not
already one of the selected representatives. The conditions that q lies
outside I and is nonadjacent to every representative do not imply this:
looplessness makes q nonadjacent to itself.

For example, in K2 take I={v}, T={v}, and p(v)=q. All nonadjacency and private
neighbour conditions hold, but replacing v by p(v) and q adds just one vertex.
Even requiring |T|≥2 is insufficient when T merely contains the support of q:
two disjoint edges, with I={u,v}, p(u)=q, and p(v)=r, give the same problem.

The clean generic API assumes q is not in the image of p on T. The intended
charging application supplies this fact because q has at least two distinct
neighbours in I while every private representative has exactly one. This
condition is also needed for the claimed cardinality increase, independently
of the independence proof.
