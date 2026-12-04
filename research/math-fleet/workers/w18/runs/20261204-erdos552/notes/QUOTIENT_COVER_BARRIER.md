# Fixed-size multiplicative quotients cannot yield dense cover interpolation

Date: 2026-12-04. Lane: w18. This is a paper proof using the standard
triangle removal lemma. It has not been formalized in Lean. It excludes
a specific algebraic construction mechanism, not arbitrary matching
covers and not the all-orders graph condition for Erdős552(ii).

## 1. Exact construction being tested

Let F be a finite field of order Q and H a subgroup of F* containing −1.
Put d=|H| and let Γ=F*/H, of order q=(Q−1)/d. The condition −1∈H makes
the following labels symmetric. Choose a set S⊆P¹(F) of base points and
put

\[
c_{uv}=[u-v]\in\Gamma \quad(u,v\in F,\ u\ne v),
\qquad c_{\infty u}=c_{u\infty}=1.
\]

On S×Γ use reflection matchings

\[
(u,x)\sim(v,c_{uv}/x),\qquad u\ne v.
\]

There are m=|S| fibers of size q; the graph has order mq and is regular
of degree m−1. This is the natural quotient of the conference/field
matching recipe. One might hope to choose S with m close to q while
choosing a field Q much larger than q.

The theorem established below is:

> If H contains an element h≠−1 and the constructed graph is C4-free,
> then |S|=o(Q), uniformly over F,H and the chosen h as Q tends to infinity.
> In particular, for any fixed d≥2 no such construction can have
> m=q−O(1) for all sufficiently large Q.

The hypothesis on h always holds for a nontrivial H in characteristic
two. In odd characteristic, choose h=1: here 1≠−1 and 1∈H. The remaining
trivial-subgroup case is characteristic two with H={1}, precisely the
conference family already used in `COVER_LANDSCAPE.md`.

## 2. Projective normalization preserves the four-cycle constraint

Represent a point of P¹(F) by a nonzero vector v_u∈F². Up to harmless
signs the label c_uv is the class of det(v_u,v_v). Changing the point
representative multiplies each incident label by a factor depending only
on that point. A projective change of coordinates multiplies every
determinant by the same nonzero determinant factor, followed by these
point-dependent factors.

For a base four-cycle u,v,w,z, the lifted cycle closes exactly when

\[
\frac{c_{uv}c_{wz}}{c_{vw}c_{zu}}=1 \quad\text{in }\Gamma.
\]

All point-dependent and common factors cancel in this ratio. Thus
projective changes preserve whether a lifted four-cycle exists. Provided
S is nonempty, send one chosen member to∞. Write A=S\{∞}⊆F after this
normalization. No assertion about preserving a particular additive
labeling or a particular diagonal completion is needed.

## 3. A weighted three-term equation has only diagonal solutions

Choose h∈H with h≠−1. If a,b,c are three distinct elements of A satisfying

\[
a-b=h(b-c),\quad\text{equivalently}\quad a+h c=(1+h)b,
\]

then the cycle∞,a,b,c has alternating label ratio

\[
\frac{c_{\infty a}c_{bc}}{c_{ab}c_{c\infty}}
=\left[\frac{b-c}{a-b}\right]=[h^{-1}]=1.
\]

It therefore lifts to a four-cycle, contrary to the hypothesis. Since
h and 1+h are nonzero, any solution with two of a,b,c equal has all three
equal. Consequently the displayed equation has only a=b=c solutions
inside A.

In the additive group of F, the triples

\[
\bigl(a,\ h a,\ -(1+h)a\bigr),\qquad a\in A,
\]

therefore form an additive matching: a first coordinate from one triple,
a second from another, and a third from a third triple sum to zero only
when all three triples have the same index a. All three coordinate maps
are injective.

## 4. Explicit triangle-removal deduction

For completeness the small-density consequence can be obtained directly
from the graph triangle removal lemma. Let X=A, Y=hA, Z=−(1+h)A.
Construct a tripartite graph with three disjoint copies U,V,W of the
additive group F, with the following edges:

- s∈U is adjacent to t∈V when t−s∈X;
- t∈V is adjacent to r∈W when r−t∈Y;
- r∈W is adjacent to s∈U when s−r∈Z.

Every triangle corresponds to a zero-sum triple from X×Y×Z and a free
choice of s∈F. There are exactly Q|A| triangles. Every edge lies in exactly
one triangle, because a zero-sum triple is one of the indexed triples
above and each coordinate map is injective. Thus these Q|A| triangles
are pairwise edge-disjoint, and making the graph triangle-free requires
at least Q|A| edge deletions.

The graph has 3Q vertices and at most Q² triangles, which is o((3Q)³).
Triangle removal says that o(Q²) edge deletions suffice. Comparing the
two statements gives Q|A|=o(Q²), hence |A|=o(Q). The bound is uniform:
the removal lemma depends only on the desired density, not on the group,
field characteristic, coefficient h, or subgroup H.

A primary source for the removal theorem is Jacob Fox, *A new proof of
the graph removal lemma*, Annals of Mathematics174 (2011), 561–579,
[DOI 10.4007/annals.2011.174.1.17](https://doi.org/10.4007/annals.2011.174.1.17),
[public article](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf).
Its introduction states the triangle-removal form used here; the proof
above supplies the particular additive-matching reduction.

## 5. Consequence and precise remaining gap

For a fixed subgroup size d≥2, q=(Q−1)/d is a positive fraction of Q,
whereas m=|S|=o(Q). Hence m/q tends to zero. The degree-to-square-root
ratio of this cover is

\[
\frac{m-1}{\sqrt{mq}}\le\sqrt{\frac m q}\longrightarrow0.
\]

Thus a fixed nontrivial quotient loses even the leading coefficient
needed for the all-orders minimum-degree condition; it cannot repair the
prime-power parameter gaps by retaining almost q fibers.

This result does not exclude quotients with d→∞. Then q can be o(Q), and
the bound m=o(Q) is consistent with m≈q. No construction of q appropriately
chosen base points in that regime is provided. Nor does the argument
apply to arbitrary inverse-paired permutations, to non-field labelings,
or to general C4-free graphs. These remain separate possibilities.

The follow-up `GROWING_QUOTIENT_REDUCTION.md` gives a power lower bound
on d in fixed characteristic for covers of degree at least √(mq)−C.
It also proves that with unrestricted d the quotient recipe represents
every symmetric cyclic reflection array. This is a precise reduction of
the remaining existence question, not an all-parameter construction.
