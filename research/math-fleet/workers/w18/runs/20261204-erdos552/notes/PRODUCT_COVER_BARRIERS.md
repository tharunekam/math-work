# Product-cover barriers

Research for w18 / `Erdos552.erdos_552.parts.ii`. These are paper proofs,
not new Lean-verified declarations. No finite search was used. The verified
Lean modules remain unchanged. The root remains unresolved.

## 1. Setup and the unavoidable tensor four-cycle

Let A be an a-fold cover of K_a and B a b-fold cover of K_b, with a^2 and
b^2 vertices and degrees a-1 and b-1. Write their matching maps as
P^A_ik and P^B_jl, with P_ki=P_ik^{-1}. The natural product has fibers
(i,j), labels (x,y), and, when i!=k and j!=l, matching

```
P_((i,j),(k,l))(x,y) = (P^A_ik(x), P^B_jl(y)).
```

It has degree (a-1)(b-1). The two classes of missing fiber pairs share
either their first coordinate or their second coordinate. Filling every
such pair can add at most a+b-2 to a vertex's degree.

For a,b>=3 the existing product edges already contain C4s, independently
of every choice of missing matching. Choose a vertex u of A with two
different neighbors u1,u2, and a vertex v of B with two different
neighbors v1,v2. Then

```
(u1,v), (u,v1), (u2,v), (u,v2)
```

are four distinct vertices forming a cycle. All four edges use distinct
coordinates in both factors and therefore belong to the original product.

In matching language, take endpoint fibers (i,j) and (i,l). Through
intermediate fibers (s,k) and (t,k), with distinct s,t!=i and k!=j,l,
the two two-step maps are both

```
(x,y) -> (x, P^B_kl(P^B_jk(y))).
```

The first factor backtracks and cancels. Adding diagonal cases cannot
remove this collision. This argument uses no reflection hypothesis.

## 2. Constant-loss repair of the tensor edges is impossible

Allow arbitrary deletions of original product edges and arbitrary
matchings in BOTH missing fiber-pair classes. Thus diagonal fillers may
mix both label coordinates in any way. Assume the resulting graph H is
C4-free and still has at most one neighbor in each other product fiber.
Write its required minimum degree as

```
delta(H) >= ab-1-C.
```

For each anchor (u,v), the original product contains a complete bipartite
block with sides

```
L_(u,v) = N_A(u) x {v},
R_(u,v) = {u} x N_B(v).
```

Their sizes are s=a-1 and t=b-1; they are disjoint because A and B are
loopless. Every original product edge belongs to exactly two such blocks:
the edge between (u1,v1) and (u2,v2) belongs to the blocks anchored at
(u1,v2) and (u2,v1), and no others.

Let e(s,t) be the maximum number of edges in a C4-free bipartite graph
with side sizes s,t. Each retained block has at most e(s,t) edges.
There are a^2*b^2 anchors, so summing the blocks gives

```
2*|E(H_native)| <= a^2*b^2*e(a-1,b-1).
```

Therefore the average native degree is at most e(a-1,b-1). Arbitrary
diagonal fillers contribute at most a+b-2 at each vertex, whence

```
ab-1-C <= e(a-1,b-1)+a+b-2,
C >= (a-1)(b-1)-e(a-1,b-1).
```

The elementary bound e(s,t)<=t+binom(s,2) follows by considering right
degrees d: d<=1+binom(d,2), and each pair of left vertices can occur in
at most one right neighborhood. Consequently

```
C >= (a-2)(b-1)-binom(a-1,2).
```

The symmetric bound obtained by interchanging a and b also holds. In
particular, a=3 forces C>=b-2. Thus no degree loss bounded independently
of a,b can repair the direct product by deletion and diagonal filling.

For balanced large factors the usual pair count and Cauchy-Schwarz give

```
e(s,t)^2 - t*e(s,t) <= t*s*(s-1),
e(s,t) <= (t+sqrt(t^2+4*t*s*(s-1)))/2.
```

For a=b tending to infinity this retains only O(a^(3/2)) average native
degree, while the target is a^2-O(1). This is a structural failure of
the product, not a small diagonal defect.

The two-block multiplicity, extremal estimate, and degree inequality
were independently checked by the counting agent and the parent.

## 3. Twisting one label coordinate still loses unbounded degree

The previous block argument requires retaining actual tensor edges.
Here is a separate obstruction allowing substantial rewiring. Keep the
product fibers (i,j) and labels (x,y), but require only this property:

> On an edge between fibers (i,j) and (k,l) with i!=k and j!=l,
> the first label changes by the original map P^A_ik. The second label
> may change arbitrarily, depending on every index and label, subject
> to the matching condition and graph symmetry.

Both diagonal fiber-pair classes remain completely arbitrary. Suppose
again H is C4-free, has no edges within a product fiber, has at most
one neighbor per other product fiber, and delta(H)>=ab-1-C.

Fix a vertex (i,x) of A. Let U be the b^2 vertices over it, with coordinates
(j,y). Native edges out of U can go only to the (a-1) neighboring A-blocks,
each of size b^2. Each vertex w in those blocks has native degree into U
at most b-1, since its own second fiber index is excluded.

Each vertex of U has at most a+b-2 diagonal neighbors. Hence its native
degree is at least (a-1)(b-1)-C. If d_w denotes w's native degree into U,
the total deficit from the maximum is therefore

```
M = sum_w ((b-1)-d_w) <= C*b^2.
```

C4-freeness gives a bound on sum_w binom(d_w,2). Pairs from the same
second-index fiber cannot occur at all, by the matching condition; each
other pair occurs at most once. Thus

```
sum_w binom(d_w,2) <= b^2*binom(b,2).
```

Deleting one edge from a neighborhood of size at most b-1 removes at
most b-2 pairs. There are (a-1)*b^2 possible w, so

```
(a-1)*b^2*binom(b-1,2) - (b-2)*C*b^2
    <= b^2*binom(b,2).
```

For b>=3 this yields the exact necessary inequality

```
2*C*(b-2) >= (b-1)*((a-2)*b-2*(a-1)).
```

For every fixed a>=3, the right side is quadratic in b while the
coefficient of C is linear; hence C must grow linearly in b. This covers
arbitrary second-coordinate twists of the original cross-coordinate
edges and completely arbitrary fillers of both diagonal classes.

It does NOT cover rewiring that breaks the first-factor projection on
those original cross-coordinate edges.

## 4. Stronger bound if the first projection is retained everywhere

If the first projection is also preserved for edges with i!=k and j=l,
the preceding argument sharpens. Now each neighboring-block vertex has
degree into U at most b, and the only unrestricted fillers have i=k,
contributing at most b-1 degree per vertex. The total deficit from b is
at most C*b^2. Counting the same eligible pairs in U gives

```
(a-1)*b^2*binom(b,2) - (b-1)*C*b^2
    <= b^2*binom(b,2),
2*C >= (a-2)*b.
```

This stronger inequality assumes first-projection preservation in the
second-coordinate diagonal cases. It must not be presented as allowing
those cases to be completely arbitrary.

## 5. Boundary cases and what remains open

* a=2 is not ruled out by these estimates. Its direct product has no
  forced K_(a-1,b-1) four-cycle. Arbitrary diagonal fillings in this case
  require separate analysis; no existence or nonexistence is claimed.
* If BOTH factor matchings are extended by independent involutive
  diagonal permutations and then tensored, a=2,b>=3 still has a collision:
  for endpoints sharing the first fiber index, intermediate paths through
  that index and through the other index both cancel in the first factor.
  This excludes that narrower componentwise filling rule, not arbitrary
  diagonal matchings.
* An arbitrary global construction that mixes both coordinates and
  breaks both projections is outside all the inequalities above.
* Even when ab is a prime power and an independent field construction
  exists, the direct tensor repair may fail. Thus these obstructions are
  not nonexistence claims for covers of order ab.

The useful conclusion is precise: a constant-loss multiplicative
construction cannot retain the natural tensor edges, or even retain one
factor projection in the stated twisted sense, for general a,b>=3.
Any successful new construction must change that global structure.

## 6. Parameter-density caution for bounded multipliers

Even a successful special multiplication rule needs an independent
bounded-gap argument. Products from a fixed finite set of primes have
arbitrarily long gaps: for any L choose distinct primes r_1,...,r_L
outside that set and use the Chinese remainder theorem to impose
N+i=0 mod r_i. Taking N sufficiently large excludes every N+i from the
multiplicative semigroup.

More generally, prime powers times multipliers bounded by B also have
arbitrarily long gaps. For each i choose two distinct primes r_i,s_i>B,
all pairwise distinct, and impose N+i=0 mod r_i*s_i. Such N+i cannot
equal m*p^k with m<=B, since one of r_i,s_i would have to divide m.
This does not exclude richer multiplicative constructions; it shows
that bounded cofactors alone do not supply bounded gaps.
