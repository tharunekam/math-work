# Global independent-set exchanges for Erdős 159

## Status and scope

This is a mathematical research checkpoint for the claimed exact root
`Erdos159.erdos_159`. It is **not a proof of that root**. The results below are
hand-proved finite combinatorial lemmas and explicit obstructions, supplemented
by exact Python checks. None of the lemmas in this note has yet been
Lean-verified. The constructions and techniques are elementary or classical;
no claim of literature novelty is made.

Before this work, the entire official brief in
`audit/prize-scout/Erdos159.erdos_159.txt` was read. This investigation does not
reuse a two-anchor neighborhood matching argument as a new solution, does not
repeat degree/triangle splits, and does not turn a single polarity example into
a universal independence theorem.

Main positive result of this investigation: if `I` is a maximum independent
set of size `a`, and `m_r` counts outside vertices with exactly `r >= 1`
neighbors in `I`, then

\[
 m_r^{r+1}\le (r+1)^{r+1}(4a)^{2r}.
\tag{S}
\]

For a triangle-free C4-free graph, the factor `(r+1)^(r+1)` can be omitted.
This would give a fixed power improvement if outside anchor degrees were
bounded uniformly. There is no such bound proved here. Combining (S) with
the ordinary pair-packing tail gives at most a logarithmic-scale improvement,
not the fixed exponent required by Erdős 159.

## 1. Definitions and the exact exchange condition

Let `G` be a finite simple C4-free graph. Equivalently, every pair of distinct
vertices has at most one common neighbor. Let `I` be an independent set,
`a = |I|`, and `H = V(G) \ I`. For `v` in `H` put

\[
 S_v=N_G(v)\cap I,\qquad k_v=|S_v|.
\]

Distinct outside supports meet in at most one point. More strongly, for each
anchor `i`, the sets `S_v \ {i}` over outside vertices with `i in S_v` are
pairwise disjoint.

If `I` is **maximum**, then for every independent `J subset H`,

\[
 |J|\le\left|\bigcup_{v\in J}S_v\right|.
\tag{E}
\]

Indeed, replacing that union in `I` by `J` gives another independent set.
Conversely, (E) for every such `J` implies that `I` is maximum: apply it to
the outside part of any competing independent set. This is a global
condition, not merely maximality or stability under a bounded number of
exchanges.

For `T subset I` and an arbitrary `B subset H`, define

\[
 B(T)=\{v\in B:S_v\subseteq T\}.
\]

Then maximum size of `I` implies `alpha(G[B(T)]) <= |T|`. Since deleting one
endpoint per edge leaves an independent set, every finite graph `F` satisfies
`alpha(F) >= |V(F)| - |E(F)|`. Therefore

\[
 |B(T)|-|E(G[B(T)])|\le |T|.
\tag{D}
\]

No C4 assumption is needed for (E) or (D).

## 2. Sharp threshold for bounded-anchor exchanges

**Lemma.** Let `r >= 2` and `T subset I`, and let `B` be any outside family
such that `S_v subset T` and `|S_v| >= r` for every `v in B`. If
`|T| < r^2`, then `|B| <= |T|`.

This does **not** require `I` to be maximum or `B` to be independent.

Proof. Write `t=|T|`. If `T` is empty then `B` is empty. For an anchor
`i in T`, let `b_i` count the members of `B` containing it. The disjoint
sets `S_v \ {i}` lie in `T \ {i}`, so

\[
 b_i(r-1)\le t-1\le r^2-2
              =(r-1)(r+1)-1.
\]

Consequently `b_i < r+1`, hence `b_i <= r`. Double counting gives

\[
 r|B|\le\sum_{v\in B}|S_v|=\sum_{i\in T}b_i\le rt.
\]

Division by the positive integer `r` proves the claim. The strict threshold
has been retained: `t=r^2` is not covered. For `r=2` the allowed values
`t=0,1,2,3` cause no exception. At `t=3`, the three two-element subsets of
`T` attain equality. At `t=4`, all six two-element subsets have pairwise
intersection at most one and give six candidates, so the conclusion fails.

**General sharpness.** In the affine plane over `F_q`, take anchors to be
the `q^2` points and candidates to be the `q(q+1)` lines. Every candidate
has `q` anchors, and distinct lines share at most one point. Thus failure
occurs at `t=q^2`. Removing the origin and all `q+1` lines through it leaves
`t=q^2-1` points and exactly `t` candidate lines, all of size `q`; this
attains equality immediately below the threshold. Prime `q` already gives
infinitely many sharp instances.

**Consequence for the research path.** If all relevant outside anchor degrees
are at least `r`, exchanges deleting fewer than `r^2` anchors cannot improve
`I` for purely incidence reasons. Stability under those exchanges therefore
adds no information. In the difficult logarithmic-degree scale, a proposed
constant-sized exchange argument cannot supply the missing power improvement.

## 3. Irregular support sizes: an exact capacity inequality

Let `T subset I`, `t=|T|`, and `B subset H` have all supports inside `T`.
Fix `r >= 2`. Partition `B` into

\[
 L=\{v:k_v<r\},\qquad U=\{v:k_v\ge r\},
\]

and, for each anchor `i in T`, put

\[
 w_i=\sum_{v\in L,\ i\in S_v}(k_v-1).
\]

Zero-support vertices do not occur through any anchor, so their apparent
`k_v-1` value is irrelevant; for maximum `I`, zero supports do not occur at
all. Disjointness through `i` gives

\[
 (r-1)|\{v\in U:i\in S_v\}|+w_i\le t-1.
\]

In particular the floor below has a nonnegative numerator, and

\[
 r|U|+\sum_{v\in U}(k_v-r)
 =\sum_{v\in U}k_v
 \le \sum_{i\in T}
       \left\lfloor\frac{t-1-w_i}{r-1}\right\rfloor.
\tag{C}
\]

This retains the distribution of small-support vertices among anchors;
the coarser pair-packing bound retains only their total cost.

One convenient consequence when `t<r^2` is

\[
 r(|B|-t)\le
 \sum_{v:k_v<r}(k_v+1)(r-k_v)
 -\sum_{v:k_v>r}(k_v-r).
\tag{C'}
\]

To prove it, let `D_v=(r-k_v)_+` and `E_v=(k_v-r)_+`. At anchor `i`,
the total incidence count `b_i` satisfies

\[
 (r-1)b_i\le t-1+\sum_{v:i\in S_v}D_v.
\]

Because `t-1 <= r(r-1)+r-2`, integrality implies
`b_i <= r + sum_{v:i in S_v} D_v`. Summing and using
`sum k_v = r|B| - sum D_v + sum E_v` proves (C'). For `t=0`, the formula
also permits zero-support candidates and is an equality for that contribution;
there is no negative-floor issue because the anchor sum is empty.

Neither (C) nor (C') establishes a supply of small-support vertices in the
hard regime. They are bookkeeping constraints, not a completed exchange.

## 4. A global random-anchor inequality

Assume now that `I` is maximum. Retain each anchor independently with
probability `p in [0,1]`, obtaining `T`. Average (D). An outside vertex is
eligible exactly when all its support is retained. An edge is eligible when
the union of its two supports is retained. Linearity of expectation gives
the exact polynomial inequality

\[
 \sum_{v\in B}p^{k_v}
 -\sum_{uv\in E(G[B])}p^{|S_u\cup S_v|}
 \le ap.
\tag{P}
\]

Independence of the events for different vertices is **not** required. The
only independence used is the independent choice of the anchors. In
particular, an argument must not silently replace `|S_u union S_v|` by
`k_u+k_v` when adjacent vertices can share an anchor.

If every member of `B` has support size `r`, and supports on every edge of
`G[B]` are disjoint, write `m=|B|` and `e=|E(G[B])|`. Then

\[
 mp^r-ep^{2r}\le ap.
\tag{U}
\]

There is also an entirely finite, integer-counting formulation. For every
integer `0 <= t <= a`, average (D) over the `t`-element subsets of `I`:

\[
 m\binom{a-r}{t-r}-e\binom{a-2r}{t-2r}
 \le t\binom at.
\tag{F}
\]

Here the binomial coefficient is zero if its lower index is negative or
larger than its nonnegative upper index. If `a<r`, the uniform stratum is
empty; interpret the entire vertex term as zero. If `a<2r`, there can be no edge
with two disjoint `r`-supports; take that entire edge term as zero. This
form is suitable for a Lean proof via finite double counting.

## 5. Proof of the stratified bound (S)

For a C4-free graph on `m>=1` vertices, counting pairs of neighbors and
applying Cauchy gives the standard estimate

\[
 e\le\frac m4(1+\sqrt{4m-3})\le m^{3/2}.
\]

Suppose first that `B` has uniform support size `r>=1` and supports on
its edges are disjoint. If `m=0` the desired bound is immediate. If `m>=1`,
choose the real probability

\[
 p=(2\sqrt m)^{-1/r}.
\]

Then `0<p<=1`, so (U) applies, and

\[
 ap\ge mp^r-ep^{2r}
 \ge \frac{\sqrt m}{2}-\frac{\sqrt m}{4}
 =\frac{\sqrt m}{4}.
\]

Therefore

\[
 a\ge\frac{2^{1/r}}4m^{(r+1)/(2r)}
 \ge\frac14m^{(r+1)/(2r)},
\]

or, equivalently using only integer powers in the conclusion,

\[
 m^{r+1}\le(4a)^{2r}.
\tag{S0}
\]

For a triangle-free graph, adjacent outside vertices cannot share an anchor,
because the common anchor would complete a triangle. Thus (S0) applies
directly to each `B_r`.

For a general C4-free graph, form the conflict graph on `B_r`: keep precisely
the edges `vw` of `G[B_r]` for which `S_v intersection S_w` is nonempty.
This conflict graph has maximum degree at most `r`. Indeed, for a fixed
vertex `v` and a fixed `i in S_v`, at most one neighbor `w` of `v` can also
be adjacent to `i`: two such vertices would be two common neighbors of the
distinct vertices `v,i`, hence would give a C4. Summing this at-most-one
count over the `r` anchors proves the degree bound.

A greedy proper coloring with `r+1` colors has a color class `W` with
`|W| >= m_r/(r+1)`. All edges of `G[W]` have disjoint supports. Apply (S0)
to `W` and multiply by `(r+1)^(r+1)` to obtain exactly (S).

This proof uses maximum size of `I`, global C4-freeness, and support-sharing
constraints together. It remains a hand proof. None of these hypotheses
may be replaced by maximality or by mere sparsity of neighborhoods.

## 6. What the stratification does and does not imply

If `k_v <= R` for all outside vertices, with an absolute fixed `R`, summing
(S) gives `n <= C_R a^(2R/(R+1))`. Consequently

\[
 a\ge c_R n^{(R+1)/(2R)},
\]

a fixed exponent above one half. The missing hypothesis is a uniform
support-degree cutoff, or some substitute forcing enough vertices into
bounded-degree strata. The root problem does not provide that hypothesis.

For an unconditional comparison, take an integer `R>=2`. The private-fiber
bound gives `m_1<=2a`. Pair packing gives

\[
 \sum_{k\ge R}m_k\le\frac{a(a-1)}{R(R-1)}.
\]

For `a>=1`, the finite sum of low strata in (S) yields the explicit estimate

\[
 n-a\le
 2a+R^2(4a)^{2-2/R}+\frac{a(a-1)}{R(R-1)}.
\tag{L}
\]

Choosing `R` of order `log a / log log a`, with a sufficiently small
constant, gives only

\[
 n=O\!\left(a^2\left(\frac{\log\log a}{\log a}\right)^2\right).
\]

For example, an integer `R` near `(log a)/(4 log log a)` makes the low-stratum
term smaller than the tail for all sufficiently large `a`. This is weaker
than the known logarithmic Ramsey improvement and is **not** a new fixed-power
bound. Formula (L), not a claim of novelty, is the concrete endpoint of this
route. It confirms that optimizing the cutoff cannot remove the growing-r
obstruction.

## 7. Explicit global-maximum obstructions

### 7.1 Punctured affine-plane incidence graphs

For a prime `q`, take points `(x,y)` in `F_q^2` other than `(0,0)` and all
affine lines not containing `(0,0)`. Join incidence pairs. There are
`q^2-1` vertices in each part, each of degree `q`. The graph is C4-free,
because two distinct points lie on at most one line. It is connected:
two nonzero points either have a retained joining line, or their joining
line passes through the origin; in the second case choose a point off that
line and connect through it in four steps.

Every independent set `J` has size at most half the vertices: count its
`q|J|` incident edges against the total degree `q|V\J|` available on the
complement. Equality forces the complement to be independent too. By
connectedness, the only maximum independent sets are the two bipartition
classes.

Thus **every** maximum independent set has all outside anchor degrees equal
to the unbounded number `q`. This refutes a blanket assertion that some
maximum independent set must have an outside vertex with bounded anchor
degree. It also shows that large equal-cardinality exchanges cannot in
general be decomposed into small equal-cardinality exchanges: the only
other maximum set is the entire opposite part.

These graphs have a linear-size independent set, so they are **not**
counterexamples to Erdős 159. Any proposed statement restricted to a hard
case with unusually small independence number must retain that restriction.

### 7.2 A nonbipartite finite obstruction: the 50-vertex graph

Use vertices `P(i,j)` and `Q(k,l)` for indices in `F_5`. Within each fixed
`i`, join `P(i,j)` to `P(i,j+1)`. Within each fixed `k`, join `Q(k,l)` to
`Q(k,l+2)`. Finally join

\[
 P(i,j)\sim Q(k,ik+j).
\]

The exact integer checker verifies 50 vertices, 175 edges, degree 7,
zero common neighbors for adjacent vertices, and exactly one common
neighbor for nonadjacent vertices. This is the classical Hoffman-Singleton
construction, not a newly discovered graph. A primary reference is
Hoffman and Singleton, *On Moore Graphs with Diameters 2 and 3*:
https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf

Number `P(i,j)` as `5i+j` and `Q(k,l)` as `25+5k+l`. An explicit independent
15-set, checked directly, is

```
0, 2, 5, 7, 11, 13, 15, 18, 21, 23, 29, 34, 38, 41, 48.
```

For any independent set of size `a>0`, writing `r_v` for outside anchor
degrees, the verified graph parameters give

\[
 \sum r_v=7a,\quad \sum r_v(r_v-1)=a(a-1),\quad
 \sum r_v^2=a(a+6).
\]

Cauchy gives `49a^2 <= (50-a)a(a+6)`, hence
`a^2+5a<=300`, hence `a<=15`. Therefore the displayed set is maximum.
For `a=15`, equality in Cauchy forces every outside anchor degree to be
exactly `3`. Equivalently, the identities give `sum (r_v-3)^2=0`.

This is a nonbipartite triangle-free example for which **every** maximum
independent set has no outside anchor degree 1 or 2. Pair packing is an
equality, and so is the triangle-free weighted-neighbor capacity:
outside degree is 4, so `sum_{w in N_H(v)} k_w = 12 = a-k_v`.
It rules out universal strict slack in those inequalities, but is not an
asymptotic obstruction to a fixed-power independence bound.

## 8. Verification and review

Run, from the workspace root:

```sh
python math-work/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/global_exchanges_check.py --max-n 6 --output math-work/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/global-exchanges-check.json
```

The completed extended run passed using Python 3.12.16 in 11.563 seconds. It
enumerated all 33,867 labelled graphs on 1 through 6 vertices, retained all
8,597 C4-free graphs, and checked 23,313 maximum anchor sets, 223,524 anchor
subsets, and 1,330,648 stratified capacity inequalities. The extension directly
checked (P) at three rational probabilities in 69,939 instances, finite
uniform-stratum counting inequalities in 312,836 instances, and integer-power
stratum conclusions in 73,676 instances. It also checked affine-plane
and punctured-plane incidence graphs for primes 2,3,5,7,11; all independent
sets were enumerated for the examples at primes 2 and 3. The 50-vertex
certificate is checked through exact adjacency and common-neighbor counts,
with the universal independence upper bound supplied by the hand proof
above, not by exhaustive enumeration of 2^50 subsets.

The script SHA-256 bound by this completed receipt is
`345f0907dc7dbe0b1e8900b8f47823093fba493f817bea2fb2f140ce6fd1faff`.

The check is evidence against implementation mistakes in the finite
constructions and inequalities. It is not a substitute for the proofs, and
is not a Lean checker receipt. Its JSON binds the script bytes by SHA-256.

The companion `coupled-counting.md` was independently reviewed. Its pair
packing, disjoint-neighbor-support argument, and summed weighted inequality
are correct. Its typical-degree comparison is appropriately marked as
scale compatibility rather than an existence theorem. In the triangle-free
case it can be sharpened to
`sum_{w in N_H(v)} k_w <= a-k_v`, because those supports also avoid `S_v`.
The stratified bound in this note is consistent with its logarithmic-scale
obstruction.

## 9. Concrete next formal obligations

1. Prove the global exchange implication (D) for maximum `Finset` independent
   sets, including the endpoint-deletion bound `alpha >= vertices-edges`.
2. Prove the disjoint-support uniform-stratum counting identity (F) by finite
   double counting. This avoids real probabilities in the initial Lean lemma.
3. Prove the support-sharing conflict graph has degree at most `r`, and extract
   a color class of size at least `m_r/(r+1)` using a greedy coloring theorem.
4. Prove the C4-free edge estimate and finish the real-variable optimization
   for (S0), with `m=0`, `r>=1`, and `0<p<=1` handled explicitly.
5. Research an additional structural property that forces a fixed bounded-r
   mass or improves the high-r tail. Without such a property, (L) is the end
   of this approach and the exact root remains open.
