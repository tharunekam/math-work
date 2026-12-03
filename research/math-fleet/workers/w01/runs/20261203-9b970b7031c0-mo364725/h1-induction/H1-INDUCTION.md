# The lower-skeleton extension in MathOverflow 364725

Let X be an integral-acyclic complex of dimension n on m vertices. The first residual hypothesis asks for a same-dimensional acyclic extension containing every (n−2)-simplex. This is one rank short of the full problem. The results below leave the general first hypothesis open.

## A simultaneous extension theorem

For each integer k let Mₖ(A) be the k-element subsets absent from A. One extension Y of X simultaneously contains every k-element subset for every rank k with 2 ≤ k ≤ n, m−k ≥ 2 and |Mₖ(X)| < 3(m−k). No condition on the original edge set is needed.

Choose an acyclic n-dimensional extension Y of maximum cardinality. At each rank j between one and n, any missing j-set e and any w outside e must have another missing j-set in e∪{w}. Otherwise e and e∪{w} form an elementary expansion preserving dimension and acyclicity. This stopping property holds simultaneously at all these ranks.

Suppose the numerical inequality holds at k. If a (k−1)-set e were missing in Y, stopping at rank k−1 and two distinct vertices outside e would supply two more distinct missing (k−1)-sets. Their three upward stars have total union of size at least 3(m−k). This contradicts inclusion of all three stars in Mₖ(Y). Thus the (k−1)-sets are complete. A missing k-set in Y now supplies an odd (k+1)-coface by the signed integral chain argument from the frozen density proof. The stopping-family count on such a coface gives |Mₖ(Y)| ≥ 3(m−k), again a contradiction.

Taking k=n−1 proves the first residual conclusion whenever |Mₙ₋₁(X)| < 3(m−n+1), independently of the number of absent n-element subsets. For any counterexample to the first residual, some maximal extension must therefore have at least 3(m−n+1) missing (n−1)-sets. The two strict Lean axioms reports in check.log concern the simultaneous theorem and its H1 specialization. They use the existing integral Acyclic definition throughout.

## An infinite family inside the submitted numerical restrictions

Take n=4 and m≥8 on vertices 0,…,m−1. Let the complex on the nonzero vertices contain every edge and every triangle except {1,6,7}. Its only tetrahedra are the four faces of {1,2,3,4,5} obtained by deleting i=2,3,4,5, together with {2,3,6,7}. Cone this complex from 0. Then add {2,3,4,5} and {1,2,3,4,5} as one elementary expansion. The resulting complex is integral-acyclic of exact dimension four with a complete graph. Its six four-dimensional faces have no common vertex, excluding a cone presentation.

Exactly one triangle is absent. There are C(m−1,3)−1 tetrahedra containing 0 and six further tetrahedra, so C(m−1,4)−5 tetrahedra are missing. For every m≥8 this is at least 3(m−4). Already at m=8 it equals 30. Each successive m increases the binomial by C(m−1,3), which exceeds the increase of three in the threshold. This family meets both recorded R2 numerical restrictions, has a genuinely incomplete desired skeleton, and falls in the proved lower-rank range. The example script checks the faces directly at three representative vertex counts.

## What one-dimension induction requires

An integral spanning (n−1)-tree of X means an integral-acyclic K between the (n−2)- and (n−1)-skeleta of X. Suppose K exists and a lower-dimensional extension theorem for K supplies an acyclic complex Z of dimension at most n−1 on these vertices, with complete (n−2)-skeleton. Then X∩Z=K. In fact any additional (n−1)-simplex σ of the intersection has its boundary in K. Its boundary bounds an (n−1)-chain in acyclic K, and subtracting that filling from σ gives a nonzero top cycle in Z. This is impossible. Mayer–Vietoris now makes Y=X∪Z acyclic, and X⊆Y preserves exact dimension n. K has exact dimension n−1 because it contains the boundary of an (n−1)-face of an n-simplex of X, and that nonzero cycle must have a filling.

Conversely, if an acyclic Z of dimension at most n−1 has complete (n−2)-skeleton and X∪Z is acyclic, Mayer–Vietoris forces X∩Z to be an integral spanning (n−1)-tree of X. This is necessary for this separate lower-dimensional construction, even if Z was chosen without designating K first.

The exact test for K takes a square submatrix of the actual oriented top boundary of X. Keep every column and select rows J. Taking as K all (n−2)-faces and the (n−1)-faces outside J gives a pair (X,K) whose sole relative boundary is this matrix. Because X is integral-acyclic, K is integral-acyclic exactly when this matrix is invertible over the integers. Acyclicity guarantees that the full-column minors have gcd one. It does not, by this algebraic argument, select a minor of absolute value one. Truncating X blindly also fails: the (n−1)-skeleton has its (n−1)-homology isomorphic to the free group on the n-simplices of X.

## Exact two-stage integral criterion

Let S be the union of X with the complete (n−2)-skeleton. In the pair (S,X) all relative chains in degrees ≥n−1 vanish, so S has no reduced homology there. Below degree n−2 its complete skeleton already fills every cycle. Its only possible reduced homology is a free lattice L in degree n−2. The long exact sequence identifies L with the kernel of the relative boundary on the free coordinates indexed by the missing (n−2)-faces. Its rank is

    r = C(m−1,n−1) − f_(n−1)(X) + f_n(X).

Indeed, the full (n−2)-skeleton has cycle rank C(m−1,n−1), and the rank of the existing (n−1)-boundary is f_(n−1)(X)−f_n(X) by exactness and injectivity of the top boundary of X.

Choose a set F of missing (n−1)-simplices. All their boundaries are already in S. Let B_F send their oriented coordinates to L, recording the boundary coefficients on the missing (n−2)-faces. An absent n-simplex is eligible at this stage when each of its (n−1)-facets is in X or F. For any collection T of such n-simplices, let C_T record their boundary coordinates on F. The desired acyclic extension exists if and only if some F,T meet both conditions:

1. The columns of B_F generate L over the integers.
2. The columns of C_T form an integral basis of ker B_F.

For the proof, write U=S∪F. Its relative chains over S lie entirely in degree n−1, so the long exact sequence gives Hₙ₋₂(U)=coker B_F and Hₙ₋₁(U)=ker B_F, with Hₙ(U)=0. The pair (U∪T,U) has only the free n-chains on T, and its connecting map into this kernel is exactly the projection C_T. This proves necessity and sufficiency. Conversely any solution provides precisely its additional (n−1)- and n-faces relative to S. This criterion includes solutions that add top-dimensional faces during lower-skeleton completion, which the separate lower-dimensional gluing argument cannot represent in general.

If r≤7, the existing finite small-minor calculation gives an immediate sufficient condition here at the new, lower degree. The full list of missing (n−1)-simplex boundary columns spans L because the complete (n−1)-skeleton kills Hₙ₋₂. Since L is a kernel of a map of free groups, it is primitive in its integer coordinate lattice. Thus the gcd of all rank-r minors is one. Through order seven the signed simplex boundary minors have absolute values only 0,1,2, so some rank-r minor has absolute value one. Its columns are a basis of L. Taking them as F and taking T empty works. The exhaustive small-minor result is prior local mathematical evidence; the separate Lean check in this directory covers the density theorem only.

## Why exactness alone cannot settle the two-stage criterion

There is an integral-acyclic finite CW analogue with a d-sphere at the bottom, for d≥2. Attach two (d+1)-cells by degrees 2 and 3. The resulting (d+1)-homology is generated by the primitive relation (3,−2). Attach two (d+2)-cells along twice and three times this relation. Finish with one (d+3)-cell along the primitive relation between these last two attachments. Each spherical attaching class exists by Hurewicz: after the previous rank is filled, the space remains simply connected and has no lower reduced homology. The resulting cellular boundary maps, from bottom to top, are

    (2,3),    (3,−2)ᵀ (2,3),    (3,−2)ᵀ.

This chain complex is exact. Nevertheless no cellular subcomplex of dimension at most d+2 containing the whole bottom sphere is acyclic. Both (d+1)-cells are required to generate the bottom integers. No single (d+2)-cell kills the resulting primitive relation, and taking both leaves top homology. This rules out inferring coordinate selection merely from abstract integral exactness; the CW attaching coefficients are unrestricted degrees. The argument gives no counterexample using the actual oriented simplicial matrices in the registered question. A general proof of H1 must use additional simplicial structure or another construction.
