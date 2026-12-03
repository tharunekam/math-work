# Ordinary consequences of the exact R47.H3 replay hypotheses

## Scope

The pinned H3 conclusion is a bound, depending only on a fixed odd powerful
core c, on all but at most one distinct prime factor of 2^a+1. Its hypotheses
include two observations of the specified decreasing-pivot orbit. H3 is not
a support-existence statement.

This note proves consequences of those orbit observations. It does not prove
H3, provide a target proof, claim a shard, or change any worker or control
state. The exact parent source and existing H2 are preserved and hash-bound.

The substantive additional results are:

* a fixed core and a bounded number of successful pivot steps allow only
  finitely many exponents a;
* a seed prime larger than 4c must root a nontrivial, disjoint factor tree;
* under an explicit congruence condition on the core, successful odd
  exponents are impossible, or must satisfy a precise internal-factor parity
  condition.

The external multiplicity-one forest itself is an elementary consequence of
the full balance identity. It is not being passed off as the uniform bound,
nor as something supplied by H2's weaker cardinality inequality.

## 1. Exact constants and the successful prefix

Fix an odd powerful c and a>=5 as in H3. Write
\[
C=C(c)=\prod_{q\mid c,\ q\ \mathrm{prime}}(1+q^{v_q(c)}),
\qquad h=v_2(C).
\]
Then the exact H3 values are
\[
u=(2^a+1)C,\qquad D=2^{a+1}c,
\qquad v_2(u)=h,\quad v_2(D)=a+1.
\tag{1}
\]
The empty product C=1 when c=1 is included.

Assume the literal H3 orbit has orbit(3)<D and
orbit((a+1)-h)=D, where subtraction is natural-number subtraction.
Let k be the first arrival time at D. D is absorbing because it has no
prime factor external to D. A step at which the guard fails is also
permanently stationary. Therefore every step before k is active, and
\[
4\le k\le(a+1)-h.
\tag{2}
\]
This handles the natural-subtraction edge: if the supplied index were at
most three, absorption would contradict orbit(3)<D.

Let p_1>...>p_k be the active pivots. Each is an odd prime, is external
to D, divides the current numerator, and occurs only once. Every active
step is exact multiplication by (p_i+1)/p_i. Thus, with S={p_1,...,p_k},
\[
\boxed{u\prod_{p\in S}(p+1)=D\prod_{p\in S}p.}
\tag{3}
\]
This derives a balanced support from the given successful orbit. It does
not assert existence of a successful orbit for any exponent.

## 2. Exact prime accounting and the forest

Let P be the internal prime set {2} union the prime divisors of c. For any
prime r outside P, taking valuations of (3) gives
\[
\boxed{\mathbf1_{r\in S}=v_r(u)+\sum_{p\in S}v_r(p+1).}
\tag{4}
\]
All terms on the right are nonnegative integers. Consequently:

* every external prime of u is squarefree and belongs to S;
* an external prime is introduced by at most one p+1, with exponent one;
* an initial external prime is never introduced by a p+1;
* a prime outside P union S divides neither u nor any p+1.

Draw an edge p to r when r is external and divides p+1. An odd such r
satisfies r< p, since 2r<=p+1. Equation (4) says every node is either an
initial root, with v_r(u)=1, or has exactly one parent. The roots are exactly
the external prime factors of u. Every node belongs to one of these trees:
following parents strictly increases its prime label and must terminate.
Thus distinct roots have disjoint descendant sets. This is a forest on all
k pivot primes, with no reused or colliding external labels.

For p in S set
\[
t_p=v_2(p+1)\ge1,\qquad
d_p=\prod_{q\mid c}q^{v_q(p+1)}.
\]
Then every node has the exact recursive relation
\[
\boxed{p+1=2^{t_p}d_p\prod_{r\text{ child of }p}r.}
\tag{5}
\]
Let w=product_(q|c)q^(v_q(u)). Internal prime valuations give
\[
\boxed{\sum_{p\in S}t_p=a+1-h,\qquad
w\mid c,\qquad\prod_{p\in S}d_p=c/w.}
\tag{6}
\]
In particular each d_p divides c, and at most Omega(c)=sum_(q|c)v_q(c)
nodes have d_p>1. Every other node satisfies p+1=2^t times the product of
its children. A leaf with d_p=1 is a Mersenne prime 2^t-1.

The existing H2 is recovered from (6) by using t_p>=1. It provides
k<=a+1-h; it does not bound k independently of a. The exact identities
(4)--(6), and the forest they encode, use the entire balance, not just H2.

Two inexpensive core filters also follow from (4): the external part of C
must be squarefree, and it must be coprime to the external part of the seed
2^a+1. These are necessary filters, not a uniform prime bound.

## 3. Large seed factors cannot be leaf roots

For every odd prime r dividing 2^a+1,
\[
\boxed{v_2(r+1)\le2.}
\tag{7}
\]
If a is even, -1 is a square modulo r, so r=1 modulo 4 and the valuation
is one. If a is odd, -2 is a square modulo r: the square of
2^((a+1)/2) is -2 modulo r. The supplementary quadratic-residue laws give
r=1 or 3 modulo 8. These cases give valuations one and two respectively.

For clarity, the latter residue criterion follows directly from Gauss's
lemma: the signs for -1 and 2 are (-1)^((r-1)/2) and
(-1)^((r-1)/2-floor(r/4)); their product is (-1)^floor(r/4), positive
exactly in classes 1 and 3 modulo 8.

Any seed prime r>4c is external, hence is a root by (4). If it were a
leaf, (5) and (7) would imply r+1=2^t d<=4c, a contradiction. Therefore
\[
\boxed{r\mid2^a+1,\ r>4c\quad\Longrightarrow\quad
r\text{ is a nonleaf root of its own disjoint tree}.}
\tag{8}
\]
In particular two large seed factors require two disjoint nontrivial trees.
This does not bound those roots: their descendants can still be large.

## 4. Fixed replay length gives finiteness, by a strict antichain

### Fixed combinatorial type

Fix c and k>=1. Label nodes in decreasing pivot order. Children then have
larger indices than their parents. There are at most
2^(k(k-1)/2) possible directed edge patterns, and fewer actual forests.
Since every d_i divides c, there are at most tau(c)^k possible odd-label
assignments. These bounds are finite and independent of a.

Fix one such forest and one such odd-label assignment. For a vector of
positive integers t=(t_1,...,t_k), define the node values recursively from
the leaves by
\[
p_i(t)=2^{t_i}d_i\prod_{j\text{ child of }i}p_j(t)-1.
\tag{9}
\]
All these values are positive even before requiring primality. Actual
successful orbits give a subset of these vectors, for which the values are
distinct appropriate primes and all other orbit conditions hold.

Every p_i(t) is nondecreasing in every coordinate. Increasing t_i strictly
increases p_i and its ancestors. Therefore
\[
G(t)=\prod_{i=1}^k\frac{p_i(t)}{p_i(t)+1}
\]
is strictly increasing whenever any coordinate increases and none decreases.
But (1), (3), and (6) require
\[
\boxed{
G(t)=\frac C{2c}\left(1+2^{-(T+h-1)}\right),
\qquad T=\sum_i t_i,\quad a=T+h-1.}
\tag{10}
\]
The right side is strictly decreasing as any coordinate increases.
Hence no two distinct successful exponent vectors of this fixed type can
be coordinatewise comparable.

### Finiteness of the antichain

Every antichain in the positive integer lattice of fixed dimension is
finite (the elementary Dickson argument). Prove the stronger sequence
statement: every infinite sequence has indices i<j with its i-th vector
coordinatewise at most its j-th vector. In dimension one this follows
because there is no infinite strictly decreasing sequence of positive
integers. Inductively, either one first-coordinate value occurs infinitely
often, or a subsequence has strictly increasing first coordinates. Apply
the ordered-index induction statement to the remaining coordinates in
that subsequence. Either case supplies the required nondecreasing pair,
contradicting the antichain property.

Thus each fixed forest/label type admits only finitely many vectors t
satisfying (10). Taking the finite union over types proves:
\[
\boxed{\text{For fixed }c\text{ and }K,
\text{only finitely many }a\text{ satisfy the H3 orbit hypotheses
with }k\le K.}
\tag{11}
\]
Equivalently there is a bound A(c,K) on all such a, and then
2^(A(c,K))+1 bounds every seed prime in this restricted class, not just
the second largest. No exponent search is used, and no numerical value
of A(c,K) is claimed.

This is a genuine extra consequence beyond the existing H2 inequality.
It rules out unbounded exponents obtained by stretching the powers of two
on a fixed finite replay pattern. It does not rule out an unbounded number
of pivot nodes, which is exactly the possibility H2 still allows.

## 5. A congruence restriction for a class of fixed cores

Assume every prime q dividing c is 1 modulo 3. This includes c=1. Suppose
an odd a>=3 has a successful arrival as above. Then
\[
\boxed{3\nmid a,\qquad
\sum_{\substack{q\mid c\\q=19\ (\mathrm{mod}\ 24)}}
v_q(2^a+1)\text{ is odd}.}
\tag{12}
\]

Here is the complete treatment of the possible core/seed intersection.
Every factor 1+q^(v_q(c)) is 2 modulo 3, so 3 does not divide C or c.
Since a is odd, 3 divides the seed. Equation (4) forces v_3(u)=1;
in particular v_3(2^a+1)=1. The identity
\[
(2^a+1)/3=\sum_{j=0}^{a-1}(-2)^j\equiv a\pmod3
\]
then gives 3 not dividing a.

The prime 3 is an initial external root, so (4) prohibits 3 from dividing
any pivot successor p+1. Every other pivot p is consequently 1 modulo 3.
In (5), all odd core factors are 1 modulo 3, and every child is also
1 modulo 3; the child 3 is forbidden. It follows that t_p is odd for
every pivot p other than 3.

Every seed prime is 1 or 3 modulo 8 by the odd-a argument in Section 3.
An external seed prime other than 3 cannot be 3 modulo 8, since that
would give t_p=2. Such external seed primes are therefore all 1 modulo
8, and they occur to exponent one. The external seed contribution is
exactly 3 modulo 8.

Let z=product_(q|c)q^(v_q(2^a+1)) be the internal part of the seed.
As 2^a+1=1 modulo 8, we must have z=3 modulo 8. A core prime that can
divide this odd-a seed is simultaneously 1 modulo 3 and 1 or 3 modulo
8, hence is 1 or 19 modulo 24. The latter class contributes 3 modulo
8 to the power of its seed valuation; the former contributes one.
Thus z=3 modulo 8 is exactly the parity condition in (12).

Consequently:
\[
\boxed{\begin{gathered}
\text{If every prime of }c\text{ is }1\pmod3
\text{ and none is }19\pmod{24},\\
\text{no odd }a\ge3\text{ can have successful arrival.}
\end{gathered}}
\tag{13}
\]
In particular this excludes every odd H3 exponent for c=1. It does not
exclude the even exponents, nor settle H3 for any unrestricted core.

## 6. The successful small witness is not vacuous

For c=1 and a=6, the literal states have numerator sequence
\[
65\ \longrightarrow\ 70\ \longrightarrow\ 80\
\longrightarrow\ 96\ \longrightarrow\ 128,
\]
using pivots 13,7,5,3. They then remain at 128. The budget is seven,
orbit(3)=96<128, and orbit(7)=128. Thus these are genuine H3
hypotheses, with four active steps.

The two rooted trees are 13 to 7 and 5 to 3. Their 2-adic labels in
pivot order are (1,3,1,2), totaling seven, and all odd labels are one.
Equation (10) reads G=65/128=(1/2)(1+2^(-6)). The seed has distinct
prime factors 5 and 13. Any valid eventual H3 bound for c=1 must
therefore have B>=5. This is a single predetermined replay check,
not an exponent scan.

## 7. The remaining number-theoretic obligation

The forest reduction and fixed-length finiteness do not supply a uniform
K(c). H2 supplies only k<=a+1-h. If H3 fails for a fixed c, choose
successful exponents whose second-largest seed factor tends to infinity.
Then a tends to infinity, and (11) forces unbounded pivot count along
a subsequence. By (6), all but at most Omega(c) of those nodes have odd
label one. By (8), two unbounded seed factors root disjoint nontrivial
trees.

Accordingly the unresolved mechanism is a family of increasingly large,
collision-free forests, overwhelmingly made of nodes
p+1=2^t times a product of external children, with two unbounded binary-seed
roots. Merely bounding repeated external multiplicities, preventing reuse,
or fixing a forest shape does not address that mechanism; those restrictions
are already accounted for above.

A uniform bound on replay length for the branch having two large seed
factors would suffice, by (11), but no such bound is proved here. Nor is
there a proof that the congruence restrictions force it. This identifies
the missing additional number-theoretic step without replacing H3 by an
asserted support-existence statement or a claimed forest bound.

## 8. Evidence and contribution disclosure

The checker binds the four specified local handoff inputs, replays only
the c=1,a=6 witness, and verifies its exact balance, prime valuations,
tree labels and normalized product. Universal conclusions are ordinary
proofs above, not finite-test inferences. No Lean source or target proof
is written, and no kernel/native verification is claimed.

The parent suggested the external-prime forest direction. This author
derived fixed-length antichain finiteness and the explicit leaf bound.
The general core congruence condition and its intersection caveat were
developed in discussion with the parent; that contribution is disclosed.
Those discussions are not independent review. The pinned H2 proof remains
credited to its existing author and is not rewritten or claimed as new.
