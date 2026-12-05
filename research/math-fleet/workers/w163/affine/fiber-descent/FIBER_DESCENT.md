# Descent of direction-affine feasibility through full fibers

Research only; Erdős 161(i) remains open. This is the independent continuation of W163's direction-affine support at cbe46a610e7fcb01ab44e070299dc1669b721f4d, using the prior W60 endpoint reduction, W163's binary lift (2283081610dcee72d390baf383462b4d57ed6b24), and the exact disjoint-span rank theorem (0a931286823e6f7c5298e5fce813b2228d9c032b). No new original-problem credit claimed.

## 1. A splitting lemma on a full binary space

Let W be a finite F2 vector space. Let c(u,v) be a normalized line sign: it vanishes when u=0, v=0 or u=v, is symmetric, and is invariant under replacing either direction by u+v (for distinct nonzero directions, it is the sign of their binary line). A triangle on x,y,z has sign c(x+y,x+z). If every tetrahedron in W has even sign sum then
```
c(u,v)+c(u+v,w)=c(v,w)+c(u,v+w).
```
Apply the tetrahedron constraint to 0,u,u+v,u+v+w; the line invariance converts its four faces to the four displayed terms. Repeated vertices give the identity automatically by normalization and line invariance.

Then c is a direction coboundary: there is h:W -> F2, h(0)=0, with c(u,v)=h(u)+h(v)+h(u+v). For a constructive proof, induct on dimension. If W=H+<e> directly, choose h on H by induction and set h(e)=0 and h(u+e)=h(u)+c(u,e). For u,v in H the formula is already true. The cocycle identity gives
```
c(u,v+e)=c(u,v)+c(u+v,e)+c(v,e)
c(u+e,v+e)=c(u,v)+c(u,e)+c(v,e).
```
For the second identity, use the cocycle on u+e,e,v: line invariance gives c(u+e,e)=c(u,e), and symmetry gives c(e,v)=c(v,e). Substituting h proves all four cases (the other mixed case follows by symmetry). This proves existence without any division or cohomology citation. Any two normalized choices h differ by a linear functional because their difference has zero coboundary.

## 2. Dense compatible sets are direction-constant feasible

If A is contained in an affine translate of W, is compatible (all its tetrahedra have even sum), and |A|>3|W|/4, then c restricted to W satisfies every tetrahedron identity. For each quadruple Q in W, at most 4|W\A| translations of Q meet the complement; this is strictly less than |W|. Thus some translate is in A. Translation invariance transfers the constraint. The splitting lemma supplies h, so g(x,y)=h(x+y) realizes every prescribed triangle on A. This is stronger than direction-affine feasibility: all linear basepoint terms can be zero. More generally the same holds whenever A contains a translate of every quadruple shape in its affine span, regardless of density.

## 3. Exact full-fiber descent (for feasibility, not probability)

Let H<=W, q:W->W/H=Q, and A=q^{-1}(B) for nonempty B subset Q. Fix an arbitrary normalized translation-invariant line sign c compatible on A. A direction-affine graph means g(x,x+u)=h_u+l_u(x) with l_u linear and l_u(u)=0. Define universal feasibility UF(A) to mean EVERY compatible line sign restricted to A admits such a graph primitive (matching all triangle signs on A). Then
```
UF(A) iff UF(B).
```
The forward direction of the proof below gives a sharper constructive reduction for a fixed c.

For any b in B the full fiber is a translate of H. For each nonzero quotient difference d in B+B, two fibers with difference d form a translate of K_d=q^{-1}(<d>), a vector subspace. All tetrahedra there are compatible, and translation invariance implies the full splitting lemma on K_d. Pick a direction primitive h_H on H. Each h_d on K_d can be adjusted by a linear functional on K_d so that h_d agrees with h_H on H: their difference there is linear and extends to K_d by choosing one additional basis coordinate. These choices glue to one direction function h on the union of K_d, since distinct K_d intersect exactly in H. Extend h arbitrarily to unused directions. Subtract its coboundary from c, obtaining c'. All triangles with vertices in at most two fibers have c'=0. Compatibility of c' on A persists.

Choose any ordinary graph primitive g for c' on A by anchoring at a vertex; compatibility is precisely the tetrahedron condition ensuring the anchor primitive works. Choose one representative r_b from each fiber and switch g by p(x)=g(x,r_{q(x)}). The resulting graph is exactly constant on fiber pairs: the vanishing triangle on x,r_{q(x)},y implies the switched value does not change when replacing x by its representative; symmetry gives the same for y. Thus g'(x,y)=G(q(x),q(y)), with G(b,b)=0. Consequently c' descends to a triangle sign on B. It is translation invariant in Q: if two quotient triangles are translates, choose lifts with the same translating element in W, which are in A because its fibers are full. The descended sign is therefore constant on binary lines, and compatible since it is a graph triangle sum.

If the descended sign has a direction-affine primitive on Q, its pullback along q is direction-affine on W: the linear basepoint term for direction u is the quotient term for q(u) composed with q, and annihilates u. Use zero for quotient direction zero. Adding the direction-constant graph h(x+y) restores c. This proves UF(B) implies UF(A).

Conversely choose a linear section s:Q->W. Pull back any compatible line sign on B by q (zero for degenerate quotient triangles). This is normalized and compatible on A, even for repeated quotient vertices by cancellation. A direction-affine primitive on A restricted to s(B) gives a direction-affine primitive on B by composing its linear terms with s. This proves UF(A) implies UF(B).

In particular, taking products with full binary spaces cannot create a feasibility counterexample. The unresolved universal-feasibility question can be restricted to sets with trivial translation stabilizer: if A+t=A for a nonzero t, take H equal to its stabilizer and descend to B. This eliminates a large structured search class. It also covers the case of a complement that is a single codimension-two coset: descend to three points of F2^2, where one triangle is trivially feasible.

## 4. Independent rank audit

The previous rank test used triangle occurrence and line-variable maps. An alternative exact dual test starts in the full edge space of A. Let T be the span of differences of triangle cycles having the same line. Then compatible old signs correspond exactly to graph primitives annihilating T. Let D be the direct sum over directions of linear dependencies of augmented edge starts (1,start modulo direction). The annihilator of the space of direction-affine graphs plus vertex switches is D intersect the graph cycle space. Consequently universal feasibility is equivalent to D intersect cycle space being contained in T. This tests exactly the same question by a different linear-algebra construction, and exposes which dependencies are responsible if there is a counterexample.

A fresh run on 912 structured sets in dimensions 4–8 included 12 Hamming balls, 300 uniform random subsets, 300 unions of random affine flats, and 300 quadratic graphs. 506 sets had a nonzero affine-cycle dependency space. No strict feasibility gap occurred. This is finite evidence only; the proof of full-fiber descent above does not assume these experiments. The largest tested affine-cycle space had dimension 1183, with translation rank 1483 (57 points in F2^6).

## Next obligations

The full analytic splitting and descent argument is not yet formalized in Lean. A separate generic Boolean fiber-gauge module formalizes the graph-collapse step and Boolean cocycle algebra; its pinned check is research-only. Restrict any further counterexample search to trivial-stabilizer sets, and attempt to show D intersect cycle space is generated by same-line triangle differences for general sets. A strict counterexample would identify a real nonlinear gain mechanism; the current theorem alone neither proves general feasibility nor decides the Ramsey endpoint. No official proof checker or publication submission is appropriate for these partial results.
