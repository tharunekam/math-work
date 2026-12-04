# Exchanges with the minimal-counterexample expansion retained

## Status

These are hand proofs and exact finite supporting checks. They do not prove
`Erdos159.erdos_159`, and they are not Lean-verified declarations. The prior
private-optimality, exact-two, criticality, frozen-critical, and coupling notes
were read first. The new results are an explicit recurrence concentrating the
remaining mixed supports, an exact inequality for the boundary of a neutral
exchange, and a sharp lower bound on a critical-edge witness's size.

No lower degree bound is dropped from a statement about a hypothetical hard
counterexample. The affine-plane example below has `n=2a` and minimum degree
one; it is a sharpness example for the local witness bound only.

## 1. The zero-supported induced graph and the exact residual

Let `I` be a maximum independent set of a finite simple C4-free graph `G`,
chosen to maximize the number of nonempty external private fibers. Use the
notation from `lex-private.md`: `I=J disjoint-union Z`, `j=|J|`, `z=|Z|`,
`a=j+z`, singleton count `s`, and a selected representative graph with `e`
edges. For an outside vertex `q`, write `S(q)=N(q) intersect I`.

Define

`V_zero = Z union {q outside I : S(q) subset Z}`,

and let `G_zero` be the induced graph on this vertex set. Then

`alpha(G_zero)=z`.                                            (R1)

The lower bound is witnessed by `Z`. Every independent set in `G_zero` can
be joined to `J`, because its outside vertices avoid `J` by their definition
and `I` is independent. A larger independent set would therefore enlarge
`I`. This proves the upper bound. This argument uses neither criticality nor
private optimality; these are only needed in later applications.

Let `M_2` be the outside vertices with exactly one support root in `J` and
one in `Z`. Let `M_high` be the mixed vertices with total support at least
three. All vertices outside `V_zero` partition into `J`, private vertices,
vertices with their entire nontrivial support in `J`, `M_2`, and `M_high`.
There are `2j-s` private vertices, and `lex-private.md` proves that the two
middle nontrivial families have total size at most `s+3e`. Therefore

`n <= |V_zero| + 3j + 3e + |M_high|`.                        (R2)

The sharper exact-two result does not remove `M_high` here. No vertex with
three or more mixed support roots has been silently charged as a two-support
gain.

Each positive-zero root pair belongs to at most one outside support. Thus

`sum_(q mixed) |S(q) intersect J| * |S(q) intersect Z| <= jz`,  (R3)

and in particular

`|M_2| + 2|M_high| <= jz`.                                   (R4)

This is an injection of actual pairs, not a C4-freeness assertion about an
auxiliary trace graph.

For a minimum-order counterexample to `n<=F(alpha(G))`, with nondecreasing
`F`, `j>0` makes `G_zero` strictly smaller. Combining (R1)-(R2) with the
smaller-graph bound gives the exact recurrence

`n <= F(z) + 3j + 3e + |M_high|`.                            (R5)

After the legitimate alpha-critical spanning reduction, `j>0` follows as
long as the graph has an edge: any critical edge supplies some maximum set
with a private neighbor, and the chosen primary optimum does at least as
well. An edgeless graph is handled separately; for `F(a)=C a^p`, `C>=1`,
`p>=1`, it is not a counterexample.

## 2. A quantitative concentration in the actual hard regime

Suppose `a>=1`, `j>0`, `F(x)=C x^p`, `C>0`, `3/2<p<2`, and

`C a^(p-3/2) >= 12`.                                        (H0)

In a minimum-order counterexample, the following statements are necessary:

`|M_high| > (C/2) j a^(p-1)`,                                (H1)

and more than `(C/4) j a^(p-1)` members of `M_high` satisfy

`|S(q) intersect J| * |S(q) intersect Z|
     < (4/C) a^(2-p)`.                                      (H2)

In particular those members have total support size in the interval

`3 <= |S(q)| < 1 + (4/C) a^(2-p)`.                           (H3)

Proof: for `0<=z<=a` and `p>=1`,

`a^p-z^p >= (a-z) a^(p-1) = j a^(p-1)`.

For example, divide by `a^p` and use `(z/a)^p<=z/a`. The checked C4 edge
bound gives `e<=j^(3/2)`. Hence

`3j+3e <= 6j sqrt(a) <= (C/2)j a^(p-1)`.

The strict counterexample inequality and (R5) prove (H1). By (R3), the
number of mixed vertices whose positive-zero support product is at least
`(4/C)a^(2-p)` is at most

`jz / ((4/C)a^(2-p)) <= (C/4)j a^(p-1)`.

Subtract this upper bound from (H1), proving (H2). Finally positive integers
`x,y` satisfy `x+y<=xy+1`, which proves (H3).

This isolates a concrete missing estimate: many mixed supports with sizes
between three and a growing power of `a` must be excluded. The recurrence
does not itself control that interval. It is not legitimate to apply a
fixed-support theorem uniformly while its support parameter grows with `a`.

## 3. Exact counts on the boundary of a neutral exchange

Let `I'` be any other maximum independent set, and put

`A=I minus I'`, `B=I' minus I`, `|A|=|B|=t>0`.

Then `B` is independent and `N(B) intersect I=A`. Inclusion in `A` follows
from independence of `I'`; a proper subset would allow replacing fewer than
`t` roots of `I` by all `t` vertices of `B`, enlarging `I`.

Let `H=V(G) minus I` and `W=N(B) intersect (H minus B)`. For `x in A` and
`w in W`, define

`d_x=|N(x) intersect B|`, `q_w=|N(w) intersect B|`,
`k_w=|S(w)|`, `s_B=sum_(b in B)|S(b)|`,
`E=sum_(w in W)q_w`,
`L=binom(t,2)-sum_(x in A)binom(d_x,2)`.

Every pair of vertices of `B` has at most one common neighbor. Its common
neighbor, if any, lies either in `A` or in `W`. Therefore

`L>=0`,
`sum_(w in W) binom(q_w,2) <= L`,                             (B1)

`|W| >= E-L`,  and  `|W|(E+2L) >= E^2`.                      (B2)

For the first conclusion in (B2), use `q-1<=binom(q,2)` for `q>=1` and
sum. For the second, Cauchy-Schwarz and (B1) give
`E^2 <= |W| sum q_w^2 <= |W|(E+2L)`.

Define the actual number of triangles with one vertex in each of `B,W,I`:

`tau=sum_(b in B) sum_(w in N(b) intersect W) |S(b) intersect S(w)|`.

For fixed `b`, the supports of its `W`-neighbors are pairwise disjoint by
C4-freeness. Their union meets `S(b)` in exactly the summands counted by
`tau` at `b`. Consequently the earlier trace coupling has the refinement

`sum_(w in W) k_w q_w <= at-s_B+tau`.                        (B3)

In particular `tau<=s_B`; and `tau=0` for a triangle-free graph. The equality
`E=sum_(b in B)(deg_G(b)-|S(b)|)` is exact, because `B` is independent and
all its outside neighbors are in `W`.

### Combine these counts with the full expansion, not just minimum degree

In a minimum-order counterexample to the nondecreasing bound `F`,

`|N[B]|=2t+|W| >= n-F(a-t) > F(a)-F(a-t)`.                   (B4)

For an integer `r>=2`, let `ell_r` count `w in W` with `k_w<r`. Every
outside support is nonempty, and `q_w>=1`, so

`r|W|-(r-1)ell_r <= sum_(w in W) k_w q_w`.

Combining this with (B3)-(B4) gives the concrete necessary inequality

`(r-1)ell_r >
   r(F(a)-F(a-t)-2t) - at + s_B - tau`.                     (B5)

Thus a proposed hard counterexample with an exchange boundary having no
support below `r` is excluded whenever the right side is nonnegative. More
generally (B5) gives the exact required number of low-support boundary
vertices. It applies to the whole function difference, including exchanges
whose size is comparable to `a`; no linear approximation is used.

The two lower bounds (B2) and (B4) cannot be combined as though either were
an upper bound. Nor can one iterate (B5) over many critical witnesses while
assuming their boundary sets are disjoint. Neither missing hypothesis has
been established. At the power scale, (B5)'s cutoff can still grow like
`a^(2-p)`, the same unresolved interval isolated by (H3).

## 4. A sharp critical-witness size bound

Let `u in I`, `v outside I`, and suppose `uv` is alpha-critical. Choose a
size `a+1` witness `D` whose only edge in `G` is `uv`. Put

`A=I minus D`, `B=D minus (I union {v})`, `t=|A|=|B|`,
`K=S(v) minus {u} subset A`.

Suppose, for some integer `r>=2`, every `b in B` has `|S(b)|>=r` and
`|K|>=r-1`. Then

`t >= r^2-1`.                                               (W1)

This is a local hypothesis on the witness, not an assumption that a
private-optimal maximum set has no support-one vertices.

Proof: the sets `S(b)` lie in `A`, any two intersect in at most one point,
and each meets `K` in at most one point (otherwise `b,v` share two roots).
For a point `x in A`, write `d_x` for the number of these supports containing
it. The other points of those supports are disjoint, yielding

`(r-1)d_x <= t-1` for every `x in A`,
`(r-1)d_x <= t-|K|` for every `x in K`.

If `t<=r^2-2`, the first inequality implies `d_x<=r`, since
`(r+1)(r-1)=r^2-1>t-1`. For `x in K`, the second implies `d_x<=r-1`, since
`r(r-1)>t-|K|`. The nonempty set `K` therefore makes `sum d_x<rt`, whereas
the `t` support sizes give `sum d_x>=rt`. This contradiction proves (W1).

If equality `t=r^2-1` holds, all rows and all support sizes equal `r`, and
`|K|=r-1`. Every point of `K` is paired by these supports with every point
of `A minus K`. Exactly `r-1` supports avoid `K`, and those supports partition
`A minus K`. These conclusions follow from equality in the same row count.

### Sharpness by an explicit affine-plane family

For a prime `r`, take the `r^2` points of the affine plane over `F_r` as `I`.
Let `u=(0,0)`. Include as outside vertices every line not through `u`, and
one distinguished line `v` through `u`. Join a point and line exactly when
incident; add no edges within either part.

There are `r^2-1` non-origin lines. On the non-origin points and these lines
the incidence graph is `r`-regular on both parts, hence has a perfect
matching by Hall's theorem. Adjoin the matching edge `uv`. A perfect
matching covers the entire graph, proving that its independent point part
of size `a=r^2` is maximum. Removing `uv` permits all outside line vertices
together with `u`, an independent set of size `a+1`; hence `uv` is critical.
The associated witness has `t=r^2-1`. All outside supports have size `r`,
so replacing (W1) by `t>=r^2` would be false.

The graph is C4-free because two distinct affine points have at most one
common line. It has `n=2a` and `deg(u)=1`, and is not claimed to have every
edge critical. It does not satisfy the growing hard-case expansion.

## 5. Why a small positive-root degree is still a missing theorem

If a fixed `0<=beta<1` and constant `K` guaranteed a positive-private root
`v` of degree at most `K a^beta` in a primary-optimal maximum set of every
nontrivial alpha-critical C4-free graph, it would close the usual induction
with a sufficiently large `F(a)=C a^(1+beta)`: `I minus {v}` is maximum in
`G-N[v]`, and minimal-counterexample expansion forces

`deg(v)+1 > C(a^(1+beta)-(a-1)^(1+beta))`.

For example the difference is at least `a^beta` for `a>=1`; choosing
`C>K+1` contradicts the proposed upper bound. This proposed degree statement
is therefore a substantive uniform polynomial estimate, not a free
consequence of edge-criticality. No proof of it is supplied here.

The source literature inspected does not provide that implication.
Doignon, Fiorini, and Joret, *Weighted graphs defining facets: a connection
between stable set and linear ordering polytopes*, §2.1, states a degree
bound in terms of the defect `n-2a`, and a finite-basis theorem for each
fixed defect. In the present potential counterexample that defect grows
with the order, so those results do not yield the required sublinear
power of `a`:
https://samuel.fiorini.web.ulb.be/papers/fdg-cfg.pdf

The old odd cycles and odd subdivisions have low-degree vertices and do not
refute the proposed degree statement. The affine witness family above has
minimum degree one and is not all-edges-critical. No new polarity-trim
classification or universal degree conclusion was obtained in this work.

## 6. Verification and exact limitations

`expansion_exchanges_check.py` checks (R1)-(R4) on every primary-optimal
maximum set, for every private-representative choice, in all labeled C4-free
graphs through six vertices. It checks (B1)-(B3), the exact boundary identity,
and the elementary threshold accounting behind (B5) on all ordered pairs
of distinct maximum sets of those graphs. It separately constructs the
affine sharpness examples at primes 2, 3, 5, and 7, checks C4-freeness, builds
and verifies actual perfect matchings, and verifies the critical-edge
certificate and all equality-case incidences. The perfect matching and
independent-set certificates establish their exact independence number;
no exhaustive 98-vertex independent-set enumeration is claimed.

The runner binds the actual command, source hashes, raw output, Python
version, timestamps, and exit status. The algebraic real-power implication
(H0)-(H3) and the minimal-counterexample assumption in (B4)-(B5) are proved
above by hand; they are not inferred from these finite graphs. Root review
independently confirmed the recurrence, concentration constants, and row
argument before this note was finalized. A separate review of these exact
saved bytes is still requested.

An exploratory multi-block completion search was also performed before
settling on the recurrence. It joined two or three copies of the earlier
17-vertex skeleton, using random greedy C4-compatible edges only among
outside vertices and excluding new representative-to-representative edges.
With seed 159451, 1,000 two-copy and 150 three-copy completions were checked
against all surviving products of the 18 original maximum sets. The intended
set was never primary-optimal. This is a bounded exploratory exclusion,
not part of the receipt or a classification of all completions; it supplies
no theorem about the still-unproved `s+2e` strengthening.
