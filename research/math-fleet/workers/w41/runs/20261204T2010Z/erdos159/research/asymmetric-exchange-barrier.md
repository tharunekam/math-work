# A growing-support barrier for swaps at boundedly many zero roots

## Result and scope

Fix `C>0` and `3/2<p<2`. For all sufficiently large primes `q` there is
a finite simple C4-free graph and a **designated independent set** `I` of
size `a=q ceil(log q)` with the following properties. The logarithm is natural.

- Its order is exactly `n=floor(C a^p)+1`.
- Exactly `j=q` roots of `I` have an outside private vertex. All those
  fibers are singletons and their representatives form an independent set.
- All ordinary outside vertices have support size `r=ceil(log q)`, consisting
  of **one** positive root and `r-1` zero-private roots. Each avoids the chosen
  representative of its own positive root. There are no ordinary outside
  vertices of any fixed support size once `q` is large enough.
- The minimum degree tends to infinity, and the **full numerical**
  smaller-graph neighborhood inequality
  `|N[B]| >= n-C(a-t)^p` holds for every independent set `B` of each size
  `1<=t<=L`, where `L ~ (C/2) r^p q^(p-1)` tends to infinity.
- A competitor cannot enlarge `I` if it removes fewer than `(r-1)^2` old
  zero roots, even if it may simultaneously change **all** positive roots.
  If it removes at most `(r-1)(r-2)` zero roots, it cannot even tie in
  cardinality while changing any zero root. A tie changing only positives
  keeps both the primary and secondary private scores exactly unchanged.
- The positive/zero cross-pair packing and the neighbor-support coupling
  hold in this actual graph, and the numerical hard-regime concentrations
  (H0)–(H3) of `expansion-exchanges.md` hold for this designated `a,j,z`.

**The designated `I` is not globally maximum.** A larger independent set is
explicit below. The graph is not asserted to be alpha-critical or a
minimum-order counterexample. The result separates the local tests above
from global maximal-cardinality hypotheses; it does not disprove any theorem
in the existing packet or give a counterexample to Erdős 159. It makes no
claim of novelty about finite-field incidence constructions.

## 1. Explicit graph

Let `D={0,...,r-1} ⊂ F_q`; for large `q` these are distinct. For each
`i∈D` and `y∈F_q` introduce an anchor `A(i,y)`. These are the designated
independent set `I`. Let `J` be the row `i=0` and `Z=I\J`. Hence
`a=rq`, `j=q`, and `z=(r-1)q`.

Set `m=n-a-q` and `L=floor(m/(2q))`. Then
`m~C(rq)^p`, `L~(C/2)r^p q^(p-1)`, and `L=o(q)`. Choose disjoint slope
sets `S,T⊂F_q`, each of size `L`, with two distinct spare slopes
`s*,c*` and one more slope `σ`. All these slopes are mutually distinct
apart from repetitions inside the same row, and are outside `D ∪ (-D)`.
This is possible since `2L+3+2r<q` eventually. In particular none is zero.

Introduce ordinary points `X(s,t)` and ordinary lines `Y(c,d)` for every
`s∈S,c∈T,t,d∈F_q`. To bring their total number to `m`, write
`h=m-2Lq`, where `0<=h<2q`. Include `min(q,h)` vertices in the spare
`X(s*,t)` row and `max(0,h-q)` in the spare `Y(c*,d)` row; choose any
fixed sets of intercepts of these sizes. Finally add `q` private vertices
`P_t`, acting as points of slope `σ` and intercept `t` for outside edges.

The only edges are:

1. An ordinary vertex of slope `l` and intercept `b` is joined to the
   anchors `A(i,b+il)` for all `i∈D`.
2. `P_t` is joined to the single anchor `A(0,t)`.
3. `X(s,t)` is joined to `Y(c,d)` exactly when `t=cs+d`. Use the same
   rule with `s=σ` for edges from `P_t` to the line side.

The full and partial rows use the same rules. In particular the entire
point side, including every `P_t`, is independent. Every ordinary support
contains precisely one point in each anchor row. The only private vertices
are `P_t`, private to `A(0,t)`. An ordinary point is not adjacent to its
positive root's representative because both are on the point side. The
line `Y(c,d)` is not adjacent to that representative `P_d`: this would
force `d=cσ+d`, but `cσ≠0`. The representative graph therefore has zero
edges and every ordinary vertex still has at least two zero support roots.

The point side has at least `Lq+q` elements, larger than `a=rq` for large
`q`. This is the promised explicit failure of global maximal cardinality.

## 2. Verification of C4-freeness and minimum degree

Every two distinct vertices have at most one common neighbor. Here is the
check for every type of pair, including the interaction between anchor
incidences and outside edges.

- Two distinct anchors in the same row cannot have a common neighbor.
  For anchors in distinct rows their two evaluations determine a unique
  slope and intercept; the ordinary point and line slope sets are disjoint.
  A private vertex has only one anchor neighbor.
- Distinct points have at most one common ordinary line by the affine
  equation. Distinct points have at most one common anchor by their
  evaluation equations (with the private rows restricted to `i=0`).
  If two points with distinct slopes `s,s'` share the anchor at index
  `i`, then `t-t'=-(s-s')i`. A common line would have slope
  `c=(t-t')/(s-s')=-i`, excluded by the choice of line slopes. For equal
  slopes and unequal intercepts neither type of common neighbor exists.
- Two distinct lines likewise have at most one common anchor and at most
  one common point. A shared anchor at index `i` gives
  `d'-d=i(c-c')`, so a common point would have slope `s=i`, excluded
  for all point slopes including `σ`.
- A point and a line have no common outside neighbor by bipartiteness of
  the outside graph. Their distinct slopes imply at most one common anchor.
- The shared neighbors of an anchor and an outside vertex must lie on
  the opposite outside side. For a fixed point of slope `s` and intercept
  `t`, its incident lines evaluate at row `i` as `t+(i-s)c`, injective
  in the line slope. For a fixed line they evaluate as `d+(c+i)s`,
  injective in the point slope. These coefficients do not vanish. Restricting
  the private row or deleting vertices from spare rows can only reduce the
  available choices.

Each point, including every private vertex, has at least one line neighbor
from every full line slope. Each line has one point neighbor from every full
ordinary point slope. Each anchor has one ordinary neighbor in each full
slope row on both sides. Thus `δ(G)>=L`.

## 3. Min-counterexample neighborhood tests up to growing size

For independent `B` of size `t`, no open neighborhood of a member meets
`B`. Distinct neighborhoods overlap in at most one vertex by C4-freeness.
The two-term inclusion-exclusion inequality gives

`|N[B]| >= t+tL-binomial(t,2)`.

As `q→∞`, `L/(C p a^(p-1)) ~ r/(2p)→∞`; also `L<a` eventually.
For `1<=t<=L` the lower bound above is at least `t+(L/2)t`. Convexity
of `x^p` gives `a^p-(a-t)^p<=p a^(p-1)t`. The exact order calibration
`0<n-Ca^p<=1` therefore gives, for all sufficiently large `q`,

`|N[B]| >= t+(L/2)t >= 1+C p a^(p-1)t >= n-C(a-t)^p`.

This proves the actual stronger numerical test `n-F(a-t)`, and not merely
the function difference `F(a)-F(a-t)`, simultaneously over all independent
sets in this stated size range. It says nothing about all larger sizes.
The parameter `a` in this comparison is deliberately the designated set's
size, not the graph's actual independence number.

## 4. Stability under multi-root exchanges

Put `d=r-1>=2`. Let an arbitrary independent competitor retain some old
anchors, removing `z₀` zero roots and `j₀` positive roots. It can insert
at most `j₀` private vertices, because each requires removal of its own
distinct positive anchor. Every inserted ordinary vertex needs all its
`d` zero roots removed. The zero-support hyperedges are linear, because a
pair of outside vertices cannot share two anchors.

If `z₀>0`, each removed zero root belongs to at most
`floor((z₀-1)/(d-1))` of the inserted ordinary supports: the other
`d-1` zero roots in their supports are disjoint. Thus their number `b`
satisfies the exact necessary bound

`d b <= z₀ floor((z₀-1)/(d-1))`.

When `z₀<d²`, the floor is at most `d`; `b<=z₀` and no cardinal
improvement is possible. When `0<z₀<=d(d-1)`, it is at most `d-1`,
so `b<z₀` and the competitor is strictly smaller. These estimates allow
all `j=q` positive roots to be removed: they count **zero roots only**.
This is stronger for mixed private exchanges than a bound on the total
number of removed anchors.

If `z₀=0`, no ordinary vertex can be inserted. A tie must replace exactly
a subset of old positive roots with their own private representatives.
All such swaps are feasible simultaneously, since the private vertices
are independent and have no other anchor neighbors. Every ordinary vertex
retains `d>=2` old zero neighbors, so cannot be private in the new set.
For each old positive root exactly one endpoint of its root/representative
pair is now outside and is private to the other. The new scores are
therefore `rho=pi=j`, precisely as for `I`. No cardinally neutral
competitor in the range `z₀<=d(d-1)` improves either score.

The argument gives an elementary reusable local criterion: if all candidates
other than a positive family payable injectively to removed positive roots
need at least `d` zero roots, and their zero supports are linear, then
fewer than `d²` zero deletions cannot yield an augmenting exchange. This
criterion does not require all roots to be private. It does not exclude
large or globally certified exchanges.

## 5. What the concentration and coupling see

Here `M_high` consists of exactly the `m` ordinary vertices, every one with
positive-zero product `d`. Therefore

`m / (C j a^(p-1)) ~ r → ∞`,
and `d=o(a^(2-p))`.

Consequently (H0), (H1), (H2), and (H3) are all numerically satisfied for
large `q`, yet no ordinary outside vertex has bounded support size. The
cross-pair packing has the explicit left side `m(r-1)`. The ratio to
`jz=(r-1)q²` is `m/q²→0`. This also illustrates why H1 need not nearly
saturate cross-pair packing. The residual obtained by deleting the closed
neighborhood of `J` is exactly the independent set `Z`; its actual
independence number is `z`. The inequalities (R1)–(R5), interpreted
numerically for this designated set and `F(x)=Cx^p`, are consistent.

The neighbor-support coupling holds in the actual graph as a consequence
of the verified absence of C4s. The numerical old uniform-stratum bound
`m_r^(r+1)<=(r+1)^(r+1)(4a)^(2r)` is also satisfied: eventually `m<=q²`
and `q<=(4r)^r`, so even `m^(r+1)<=(4a)^(2r)`. The only remaining stratum
is private, with size `q<=a`.

One can sample positive and zero roots with different probabilities `x,y`
in the earlier random-anchor method. For a uniform mixed layer with `b,c`
roots on the two sides, a vertex survives with probability `x^b y^c`,
and an edge with disjoint endpoint supports survives with its square. The
expected number of sampled roots is `jx+zy`. In this explicit profile,
`(b,c)=(1,r-1)` and `(j,z)=(q,(r-1)q)`, so weighted AM–GM gives

`jx+zy >= a (x y^(r-1))^(1/r)`,

with equality at `x=y`. At fixed eligibility probability, separately
sampling the two colors thus cannot improve the ordinary symmetric
optimization for this profile. This is a statement about the bound obtained
from those sampling weights; a global exchange on individual outside
subfamilies is much stronger. In particular the independent point side
violates the global maximum-set exchange inequality outright.

A useful missing input would have to use global maximum sets or
alpha-critical witnesses in a way not reducible to the local exchange
bounds and checked expansion ranges above. Nothing in this construction
precludes such an argument.

## 6. Independent review of the existing recurrence inputs

The cross-pair source and guard were reviewed at SHA-256
`dad628495483c7766d44f488223b68d5beb3e87d505ba48cb1db8636a88ea2ed`
and `ecba45c5146b96e54d0b7e8890aa32f579a88a9cc2dcf3e319e6642e2be2aaf7`.
Every cross pair is an actual ordered product of one neighbor in each of
the two disjoint anchor classes. C4-freeness gives pairwise disjointness of
these product fibers as the outside vertex varies. Summation and the two
threshold corollaries have the claimed direction; the high-support weight
two uses positivity on both sides and total size at least three. No
ambient finiteness or mistaken simplicity of an auxiliary trace graph is
needed. The eight literal guards preserve the hypotheses.

The hand recurrence note reviewed was `research/expansion-exchanges.md`,
SHA-256 `b995b3420f270e5670674aab08335886f1bad6e3212c0b2092d3c4e9a0fa9110`.
The support partition covers the vertex set disjointly, and a maximum
`I` has `alpha(G_zero)=z` by joining independent residual vertices to
`J`. The finite-edge estimate and (H0) absorb `3j+3e` in (H1); the
threshold calculation in (H2) uses a true upper bound on the number of
large-product mixed vertices. No sign error or missing term was found in
(R1)–(R5) or (H0)–(H3). The reviewer authored the residual Lean module;
this paragraph is independent review of the other agent's cross-pair
module and hand recurrence, not independent self-certification of that
residual module. This note supplies no kernel receipt.

## 7. Reproducible finite incidence check

The following deliberately small instance checks the graph construction,
not the asymptotic calibrated-order argument. It has two nonempty spare
rows, a private row, a larger independent point side, and all vertex-pair
types in the codegree check. Python executed the code with exit status 0;
its output was `679 148 37 494 296 7 1` (order, designated independent
size, positive roots, ordinary mixed vertices, larger independent point
side, minimum degree, maximum codegree). The large-prime theorem above
is proved symbolically, not by extrapolation from this check.

```python
from collections import Counter
from itertools import combinations

q, r, L = 37, 4, 6
D = range(r)
A = [('A', i, y) for i in D for y in range(q)]
X = [('X', s, t) for s in range(4, 10) for t in range(q)]
X += [('X', 17, t) for t in range(q)]
Y = [('Y', c, d) for c in range(10, 16) for d in range(q)]
Y += [('Y', 18, d) for d in range(13)]
P = [('P', 16, t) for t in range(q)]
V = A + X + Y + P
N = {v: set() for v in V}
def edge(a,b):
    N[a].add(b); N[b].add(a)
for v in X+Y:
    _, s, t = v
    for i in D:
        edge(v, ('A', i, (t+i*s)%q))
for v in P:
    edge(v, ('A', 0, v[2]))
for v in X+P:
    _, s, t = v
    for w in Y:
        _, c, d = w
        if (t-c*s-d)%q == 0:
            edge(v,w)
I, J = set(A), {v for v in A if v[1]==0}
pairs = Counter()
for v in V:
    pairs.update(combinations(sorted(N[v]),2))
assert max(pairs.values()) <= 1
assert all(len(N[v]&I)==r and len(N[v]&J)==1 for v in X+Y)
assert all(('P',16,v[2]) not in N[v] for v in X+Y)
assert all(N[v]&I == {('A',0,v[2])} for v in P)
assert not any(N[v]&I for v in I)
assert not any(N[v]&set(X+P) for v in X+P)
print(len(V), len(I), len(J), len(X+Y), len(X+P),
      min(map(len,N.values())), max(pairs.values()))
```

