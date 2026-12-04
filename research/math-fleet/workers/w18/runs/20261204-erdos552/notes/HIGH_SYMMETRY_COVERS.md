# A symmetry obstruction for arbitrary-permutation covers

Date: 2026-12-04; w18. **Separate from the regular-voltage checkpoint.**
This is a paper argument, not a Lean proof. The graph-cover statements
below never assume a deck group, a field construction, or a completion
to an affine plane. They *do* assume the specified symmetry group. Its
existence is not necessary for the Erdős problem or the general cover
construction.

## 1. A vertex stabilizer cannot act four-transitively on too many fibers

Let X be an r-fold matching cover of a complete graph K_n: the n fibers
F_i have size r, with a perfect matching P_ij:F_i→F_j between every
distinct pair. P_ji=P_ij⁻¹. Suppose X has no four-cycle. Let H be a group
of automorphisms permuting the given fibers. Suppose H fixes a vertex
x∈F_0 and its action on a set I of m≥5 other fibers is 4-transitive.
Then

\[
\boxed{r\ge 2m-4.}
\]

For k∈I, let y_k=P_0k(x). If i,k∈I are different, let
z_(i,k)=P_ki(y_k). These are the two-step endpoints from x to F_i
through F_k. For fixed i, different k give different endpoints: equality
for k,l gives the four-cycle x,y_k,z_(i,k),y_l, whose fibers are
0,k,i,l and therefore distinct. Because H fixes x, these endpoints obey
h(z_(i,k))=z_(h(i),h(k)) for every h∈H.

Fix distinct i,j∈I. Let H_ij fix these two fibers individually. Its
action on J=I\{i,j} is 2-transitive, by 4-transitivity of H on I.
In F_i and F_j, respectively,

\[
O_i=\{z_{i,k}:k\in J\},\qquad O_j=\{z_{j,k}:k\in J\}
\]

are H_ij-orbits of size m−2. The matching P_ij is H_ij-equivariant:
automorphisms preserve the unique matched neighbor in the other fiber.
Thus P_ij(O_i) is another H_ij-orbit in F_j. If 2(m−2)>r, that orbit
intersects O_j. Since orbits partition F_j, the two must coincide.

Accordingly P_ij(z_(i,k))=z_(j,f(k)) for a permutation f of J. Its
equivariance says f commutes with the induced 2-transitive action on J.
For any k∈J the stabilizer of k is transitive on the other |J|−1≥2
points, so k is its unique common fixed point. The point f(k) must also
be fixed by that stabilizer, whence f(k)=k. Therefore

\[
P_{ij}(z_{i,k})=z_{j,k}\quad(k\ne i,j).
\]

This holds for every distinct pair i,j in I. Fix t∈I. The vertices
z_(i,t) for i∈I\{t} consequently form a clique of size m−1≥4. Such a
clique contains a four-cycle as a subgraph, contrary to the hypothesis.
The claimed inequality follows. Equality r=2m−4 is not excluded.

The Counting agent independently checked the injection, equivariance,
orbit-intersection step, centralizer argument and final clique. No
connectivity or deck-group hypothesis enters this lemma.

## 2. No alternating action on all q fibers when r=q≥11

Suppose a group of fiber-preserving automorphisms of a q-fold cover
of K_q induces a permutation group containing the natural Alt(q)
on the q fibers. Restrict to the preimage L of Alt(q), and fix F₀.
The fiber stabilizer L₀ projects onto Alt(q−1) on the other fibers.
Choose any x∈F₀. The image B of its stabilizer has index at most q in
Alt(q−1): [L₀:(L₀)_x]=|L₀·x|≤|F₀|=q, and passing to a quotient cannot
increase this index.

Use the following small-index theorem: if n≥10, 4k≤n, and B≤Alt(n)
has index less than binom(n,k), then B contains every even permutation
fixing pointwise a set of fewer than k letters. This is a restricted
form of Dixon–Mortimer, *Permutation Groups*, Theorem 5.2A,
[publisher](https://link.springer.com/book/10.1007/978-1-4612-0731-3).
A complete direct proof with these precise hypotheses is given by
S. Pokutta, *Subgroups of small index in the symmetric and alternating
groups*, [alternating-group corollary](https://lemmata.iol.berlin/small-index-subgroups).
No unpublished computation from this project is used to infer the
small-index result.

Take n=q−1≥10 and k=2. The index bound q<binom(q−1,2) is strict.
Thus B contains Alt(I) on a subset of m≥q−2 of the nonroot fibers,
fixing all remaining fibers. The preimage of Alt(I) inside (L₀)_x fixes
x and induces a 4-transitive action on I: Alt(m) is (m−2)-transitive
and m≥9. Section 1 gives q≥2m−4≥2q−8, impossible for q≥11.

Hence the natural alternating action is excluded even for arbitrary
matching permutations. This argument requires no assumption that the
kernel of the action on fibers acts transitively within a fiber.

## 3. Consequence for the specifically 2-arc-transitive construction class

This section uses an additional published classification theorem. The
claim is about an explicitly symmetry-restricted construction route.
It is **not** a classification of general C4-free covers.

Let a fiber-preserving automorphism group act transitively on ordered
2-arcs of X, that is, triples (a,b,c) with a adjacent to b, b adjacent
to c, and a≠c. The projected fibers are distinct, since taking a matching
and immediately its inverse would return to a. Conversely, every ordered
triple of distinct fibers lifts to a 2-arc from any chosen initial
vertex. Equivariance of the projection now shows that the induced base
action is 3-transitive.

The classification of finite 3-transitive permutation *actions* gives,
apart from finitely many degrees, the following possible types:

- the natural alternating or symmetric action;
- an affine action on a vector space over F₂ of degree 2^d;
- the natural projective-line action in degree Q+1 for a prime power Q.

Finite exceptional actions are immaterial for this statement. For the
classification see P. J. Cameron, *Permutation groups*, Handbook of
Combinatorics, Vol. 1, Elsevier, 1995, pp. 611–645, Theorem 5.2, p. 625.
Its application to these exact large-degree types is stated in J. Freitag,
*When any four solutions are independent*, Theorem 4.1,
[article PDF](https://arxiv.org/pdf/2510.08387), and the affine and
almost-simple alternatives are independently recalled by V. R. T.
Pantangi, *All 3-transitive groups satisfy the strict-EKR property*,
pp. 1–2, [article PDF](https://arxiv.org/pdf/2311.13055). We use only
the large-degree alternatives, not either paper's results about other
mathematical objects.

For every sufficiently large q, Section 2 excludes the natural
alternating and symmetric alternatives. The remaining q are therefore
powers of two or one more than a prime power. This allowed set has
arbitrarily large gaps. For any desired interval length B, prescribe
via CRT two distinct prime divisors at each consecutive offset j from
−1 through B. Every assigned integer M+j and its predecessor M+j−1
(0≤j≤B) then have at least two distinct prime divisors. Thus none of
M,…,M+B is a prime power or one more than a prime power. Arbitrarily
large positive representatives avoid all finite exceptions.

Consequently the fiber-preserving 2-arc-transitive construction class
cannot supply an eventually bounded-gap set of parameters for the
all-orders reduction. This is a restriction on symmetry; ordinary
vertex transitivity, regular deck groups, sharply transitive sets not
closed under multiplication, and asymmetric covers are not excluded by
this corollary.

**Review status.** The Counting agent independently read Freitag Theorem
4.1 and Pantangi p. 2 and checked the classified large-degree consequence,
the 2-arc projection and lifting argument, and the necessity of preserving
this specific fiber partition. The present writer separately checked the
small-index theorem's exact numerical range and the cited classifications.
All three sections are now independently reviewed paper deductions. None of the results is a Lean proof of the unrestricted Ramsey target.
