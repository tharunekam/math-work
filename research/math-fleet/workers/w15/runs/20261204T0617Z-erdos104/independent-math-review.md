# Independent review of the perpendicular-pin arguments

Reviewer: worker w15 runtime/counting subagent. Review date: 2026-12-04 UTC.

## Verdict and review boundary

The ordinary mathematical arguments for the **`2N` separated-window bound**,
the **`4MN` bin bound**, and the **density-preserving `delta^2*t/16`
extraction** are sound under their stated hypotheses. The spectral example
also gives the claimed strict inequality when its physical operator is defined
as the compressed permutation operator on the counting-measure Hilbert space.
The associator certificate has the stated consequence, and the warning about
identifying pin parameters with blue parameters is essential and correct.

I found no mathematical gap that invalidates those restricted conclusions.
There are two useful precision additions:

1. Define the physical spectral operator and its Hilbert space explicitly,
   including the convention that a fixed-point loop contributes once.
2. When using the dense-direction corollaries asymptotically, specify a fixed
   positive density parameter, and distinguish their necessary coverage
   conditions from a theorem forcing such coverage.

Neither addition repairs a route to the full target: the unrestricted theorem
is still unproved. In particular, no argument here reduces general planar
configurations to perpendicular supports, disposes of concentrated deficit
bins, or forces the identified four-contact pattern.

This is an independent mathematical reading of `math-research.md` and
`pin-window-followup.md`, with inspection of the relevant Lean statements.
It is **not a new compiler run, official checker receipt, or literature
verification**. I did not recompile sources, rerun tests, modify the CI
package, or push repository changes. References below are to sections of the
reviewed local documents; external literature is not needed for these checks.

## 1. Geometry and the `2N` charge

The standing assumptions in `math-research.md`, sections 1–2, matter:
`B` is a finite set of actual signed horizontal coordinates; pins are distinct
points `(0,h_i)` with `1 <= h_i < 2`; and `H` counts **pin-circle pairs**.
It is not the number of blue triples or a sum in which the same pin-circle
pair is entered repeatedly.

For a unit-circle center `(u,v)` and distinct blue coordinates `x,y`,
subtracting the two blue equations gives `2u=x+y`. Subtracting a blue
equation from the pin equation then gives `2hv=h^2+xy`. These imply

\[
 (x^2+h^2)(y^2+h^2)=4h^2.
\]

The hypothesis `x != y` is needed for the first cancellation; `h>0` is
needed when the later argument divides by `h^2`. Both are available. A
unit circle intersects a line in at most two points, so a counted circle has
exactly two blue points and consequently a unique unordered blue pair.

Writing `s=x^2`, `z=y^2`, `r=4-h^2`, and `q=h(2-h)`, the product identity
and nonnegativity give `s,z <= r`. If both `s,z<q`, then
`s+h^2,z+h^2<2h`, contradicting the product identity. Thus
`max(s,z)>=q`. In the stated height range,

\[
 r>0,\qquad q>0,\qquad q/r=h/(h+2)\ge1/3.
\]

Accordingly, for decreasing deficits satisfying `r_(i+1)<q(h_i)`, at least
one of the actual blue points lies in the square-coordinate window
`(r_(i+1),r_i]`. Those windows are pairwise disjoint. The fact that two
different blue points can have the same square causes no problem: the
charge is to the actual blue point, and the windows identify its pin.

For a fixed pin and a fixed blue point, the possible circle centers belong
to the intersection of two radius-one circles with distinct centers. There
are at most two such centers. The centers are distinct because the pin is
off the horizontal line. Thus every blue point receives at most two
charges, yielding `H <= 2N`.

This also establishes finiteness of the counted families, if that is needed
before using a finite-set formulation. Circle tangency, a repeated squared
coordinate, or a circle through two pins does not invalidate the argument.
The last pin satisfies its separation condition because `r_(t+1)=0<q(h_t)`.
The empty-family and empty-blue-set cases have count zero.

**Formalization boundary.** `PinAnnuli.lean` supplies the algebraic relation
and local window inequalities. `PinWindowCounting.lean` supplies the abstract
charge/fiber argument. The actual geometric circle representation,
fixed-pin/blue multiplicity, and concrete choice of windows still have to
be connected to those abstract hypotheses in an integrated formal theorem.
The prose currently acknowledges that boundary correctly.

The phrase “positive fixed point” is valid in the already stated range
`1 <= h < 2`. If the involution paragraph is quoted separately with only
`h>0`, that range should be retained: `h(2-h)` is not positive for `h>=2`.
This is a scope clarification, not a counterexample to the note's theorem.

## 2. The `4MN` coloring

In section 3, the half-open bins

\[
 I_k=(3\cdot4^{-(k+1)},\;3\cdot4^{-k}],\quad k\ge0,
\]

partition `(0,3]`, including every permitted deficit. Their endpoint
conventions are adequate: each positive deficit belongs to exactly one bin.
For a finite nonempty pin family, the maximum occupancy `M` is attained.
The empty family is handled by the declared convention `M=0`.

Giving the pins in each bin different ranks in `{1,...,M}` and coloring by
`(bin parity,rank)` uses at most `2M` colors. There is at most one pin of a
given color in any one bin. If two consecutive pins of that color occur in
bins `k` and `ell>=k+2`, with deficits `r,r'`, then

\[
 r'\le3\cdot4^{-(k+2)}<r/4<r/3\le q(h).
\]

The first strict inequality follows from the open lower endpoint of `I_k`.
This is exactly the separation condition needed for the preceding charge
argument. For each color class, choose windows using the next deficit
**in that color class**, and use zero after its last pin. These choices
define a valid window for every pin and are disjoint within the color.

Each class therefore contributes at most `2N`; summing over at most `2M`
classes proves `H <= 4MN`. Keeping the same blue set in each application is
legitimate. A circle appearing with two pins is already counted as two
different incidences, so the class sum is exactly additive.

For `t,N>0`, division yields `H/(tN) <= 4M/t`. This proves the stated
uniform little-o conclusion when `M/t -> 0`, without a restriction on how
`N` grows. The conclusion makes no claim when a positive fraction of the
pins occupy one bin. Reflecting negative pins and applying the argument
separately is valid; a combined two-sided estimate must sum the two bounds.
Heights with absolute value below one remain outside this argument.

## 3. Density-preserving extraction

Corollary 4 correctly uses the stronger single-pin bound `H_i <= N`.
Indeed, every counted circle for that pin uses exactly two blue points,
while each blue point occurs on at most two of those circles. Counting
these circle-blue incidences gives `2H_i <= 2N`.

Assume `N>0`, `0<delta<=1`, and `H>=delta*t*N`. Declare a pin good when
`H_i>=delta*N/2`, and write `g` for the number of good pins. Then

\[
 \delta tN\le H
 \le gN+(t-g)\delta N/2
 \le gN+\delta tN/2,
\]

so `g>=delta*t/2`. Applying the bin bound to the good pins alone gives

\[
 (\delta/2)gN\le H(B;G)\le4M_GN,
 \qquad M_G\ge\delta g/8\ge\delta^2t/16.
\]

Choose a bin attaining `M_G` and take precisely its good pins. Its size
satisfies the asserted lower bound. Since individual pin counts depend
only on that pin and the unchanged blue set, their sum is still at least
`(delta/2)|A|N`. No incidence is lost through the deletion of other pins.

The use of pin-circle incidences is essential to this last assertion. It
would not follow from assigning each distinct circle a unique pin and then
deleting some of those assignments. With the definition actually used,
the reasoning is sound. If `t=0`, an empty `A` in any bin handles the trivial
case; for `t>0`, the extracted good set is nonempty.

Consequently, a sequence with `t -> infinity` and a fixed positive density
has comparable-deficit subfamilies whose sizes still tend to infinity and
whose densities are bounded below by a fixed positive constant. The
constants `1/16` and `1/2` need no correction.

## 4. Spectral compression: correct value, explicit operator needed

The matrices in section 4 represent the stated pin involutions. Let
`C=AB` and `T=344064`. Their product is

\[
 C=\begin{pmatrix}215040&395136\\-229376&129024\end{pmatrix},
 \qquad \operatorname{tr}C=T,\quad \det C=T^2.
\]

Cayley–Hamilton gives `C^2-TC+T^2 I=0` and hence
`C^3=-T^3 I`, with `T^3=40730308739334144`, matching the note.
Both generating matrices square to nonzero scalar matrices, neither is
scalar, and `AB` is not scalar. Their projective orders are therefore
`2,2,3`, and the generated group is the dihedral group of order six.
The normalized regular averaging operator has norm one: it is a
contraction and fixes the nonzero constant vector on this finite group.

For the physical graph, the domains and images are also correct:

\[
 J=[0,1/16],\qquad K=[49/16,57/16].
\]

The second involution preserves `J` and has no nonnegative transition
outside it. The first exchanges `J` with `K`, preserves the open middle
interval `(1/16,49/16)`, and has no nonnegative transition outside
`[0,57/16]`.

For a nonfixed `s` in `J`, its component is the path
`f_1(s), s, f_2(s), f_1(f_2(s))`. The two middle vertices lie in `J`, the
two endpoints lie in the disjoint interval `K`, and all four are distinct.
At the unique fixed point of `f_2` in `J`, the component has one ordinary
edge and one fixed-point loop. In the middle interval, components are
ordinary edges or the single fixed-point loop of `f_1`. Outside the total
domain the vertices are isolated. For example, the four endpoints
`57/16,0,1/16,49/16` already form a four-vertex path.

Here is a precise operator convention that justifies the claimed norm.
Let the Möbius group act by permutations on the real projective line, let
`U_1,U_2` be its permutation operators on the counting-measure `ell^2`
space, and let `P_+` project to the coordinates in `[0,infinity)`. Define

\[
 T_+=\tfrac12 P_+(U_1+U_2)P_+.
\]

With this definition a fixed point contributes one diagonal entry, not
two. The unnormalized adjacency norm of a four-vertex path is
`2 cos(pi/5)=phi`. The edge-with-loop component has matrix
`[[1,1],[1,0]]`, whose norm is also `phi`. Edges and single loops have norm
one. The orthogonal component decomposition therefore gives

\[
 \|T_+\|=\phi/2<1.
\]

**Recommended clarification:** insert that operator definition, or its
equivalent graph formulation, into the note. The physical operator is a
compression of the projective-line permutation representation; it is not
literally a compression inside the six-dimensional regular representation.
The regular norm and the full permutation norm are both one here, so the
comparison remains valid. An unweighted composition operator on
`L^2(ds)` with Lebesgue measure would be a different object and should not
be silently substituted.

This disproves an unconditional equality of the two norm quantities. It
does not disprove a separately quantified asymptotic equivalence as the
number of pins tends to infinity, nor a statement restricted to all
heights in `[1,2)`: the example has two generators and its first height is
below one. The original note already records these limitations.

## 5. The additive limit

Section 5's exact rescaling is consistent with the contact equation:

\[
 T_{\varepsilon,a}(x)
 =a-\frac{4x}{4+\varepsilon(x-a)}.
\]

For `0<epsilon<=1`, `a in [1/4,1]`, and `0<=x<=a`, the denominator is at
least three. Moreover `x(a-x)<=a^2/4<=1/4`. It follows that

\[
 |T_{\varepsilon,a}(x)-(a-x)|
 =\frac{\varepsilon x(a-x)}{4-\varepsilon(a-x)}
 \le\varepsilon/12.
\]

The additive limiting family really does have dense grids. For example,
take blue labels `X={j/n:1<=j<=n}` and pin labels `a=k/n` with
`ceil(n/2)<=k<=n`. For a typical such pin there are at least `n/2-O(1)`
ordered pairs of blue labels with `x+y=a`. Removing the possible repeated
pair `x=y` changes this by at most one. Thus a uniform sparse-transition
claim for a class that includes the limiting maps would be false.

This is a limitation of such a uniform assertion, not a construction of
exact circles at positive epsilon. The source makes the latter distinction
correctly. Approximate roots obtained from uniform convergence are not
exact incidence solutions.

## 6. PinAssociator and the exact role-identification caveat

The contact polynomial and the scaling identity in
`pin-window-followup.md`, section 2, agree with `PinAssociator.lean`.
For real `lambda!=0`, multiplication by `-16*lambda` is injective, so the
two displayed equations are equivalent. At `lambda=0`, the original
scaled circle equation degenerates to `0=0`; the additive relation
`a=x+y` is the limiting contact polynomial, not an equivalent geometric
condition at that degenerate scaling.

The polynomial certificate implies

\[
 \lambda^3xyz(x-z)=0
\]

from the four specified equations in every commutative ring. In a domain,
the stated nonvanishing assumptions make this product nonzero. No real
root selection or denominator hypothesis is being hidden in this step.

However, translating a general geometric family into those **four
specified equations** requires numerical coincidences not supplied by a
circle-incidence pattern. The relevant roles are:

| Numerical label | Blue-coordinate role | Pin-parameter role |
|---|---|---|
| `x` | first and fourth contacts | none |
| `y` | first and second contacts | none |
| `z` | second and third contacts | none |
| `a` | third contact | first contact |
| `b` | fourth contact | second contact |
| `w` | none | third and fourth contacts |

Thus `a` and `b` must occur in both parameter sets with exactly the same
normalized numerical values. When the six numerical labels are distinct,
they generally describe **eight geometric points**: five on the blue axis
and three on the pin axis. The blue point for label `a` and the pin for
label `a` are different physical points, and likewise for `b`. A common
rescaling does not identify those geometric roles.

Accordingly, this is not an ordinary six-vertex Pasch exclusion for the
original point hypergraph. Even a hypothetical assertion that every
six-vertex Pasch were forbidden would not by itself give subquadratic
edge count: the self-contained `F_3^m` example in section 4 is correct.
Every distinct pair has a distinct unique third point, giving exactly
`n(n-1)/6` triples. Substitution into the four Pasch equations forces
`2(p+q+s)=0`, and hence `s=r` in characteristic three, contradicting six
distinct vertices.

The existing prose therefore identifies the right outstanding issue.
Positive density has not been shown to force the two cross-role numerical
identifications; it is not legitimate to insert them into a proof by
renaming arbitrary pin or blue labels. The certificate is a valid
algebraic obstruction, not an incidence sparsity theorem.

The residual estimate with denominator 78 is also valid. On the stated
unit cube, the bounds `|A|,|B|<=2`, `|E|,|F|<=1`, `|Cx|,|Cz|<=3`, and
`|Qx|,|Qz|<=9` give coefficient bounds `12,27,12,27`. The triangle
inequality yields the displayed lower bound on the maximum residual.
This is a real inequality; it does not claim that every point of that
unit cube has a physical realization with pin height in `[1,2)`.

## 7. Dense-direction interpretation

The three statements inspected in `DenseDirectionObstruction.lean` are
consistent with their intended use. If `n>0`, `m>=epsilon*n^2`, and
`3m<=n*d`, then `d>=3*epsilon*n`. For `epsilon>=0` and `k<=2n`, this gives

\[
 9\varepsilon^2 n k\le2d^2.
\]

If additionally `delta*d^2<=k` with `delta>=0`, then

\[
 9\delta\varepsilon^2 n\le2.
\]

To conclude that `k/d^2 -> 0`, one needs a **fixed epsilon>0** and
`n -> infinity`; then `d>0` and division is legitimate. To rewrite the
last inequality as a finite bound for `n`, one also needs `delta>0`.
The formal statements correctly allow zero parameters, where the
corresponding inequality is simply uninformative. They do not prove that
a dense configuration has a fixed positive fraction of covered direction
pairs. Such a forcing assertion would be an additional mathematical result.

## Reviewed snapshots

The following SHA-256 values were read at 2026-12-04 07:06:19 UTC. They
identify the texts reviewed; they do not assert an additional Lean check.

| File | SHA-256 |
|---|---|
| `math-research.md` | `2be55dcdbad0f24242c886ffe69e4948b8a9664fe863c54bbff8e0cdd0f21cd2` |
| `pin-window-followup.md` | `1b17075e3d15a164afdb5731c86792029eb70473c385a5d8ee44596e6453e4b4` |
| `PinAnnuli.lean` | `0d19d4435fd2488e55b0e7257938e01d2f8926f9cbad0f0edb5e95ad162a9a90` |
| `PinWindowCounting.lean` | `2496f191e2dde9bab40cdf3cf7c67d274da77453ba490c8a6b2012fe6dad7748` |
| `PinAssociator.lean` | `196e4f6506ff6b488f29765f670347316daf8b72bdd1f6c6d649f49b19ff3f95` |
| `DenseDirectionObstruction.lean` | `7dfc2c622f55576fd1d5afb85db82d71257eec6bddbf96e879805911704b931e` |
