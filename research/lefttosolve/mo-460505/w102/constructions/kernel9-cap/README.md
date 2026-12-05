# Eliminate the rank-two kernel with a three-dimensional common quotient kernel

Conditional obstruction for the regular F_3^7 translation model at (v,k,m)=(2187,3,27); not the unrestricted registered existence statement. No hosted case intervals are changed. Prerequisites: ../LINEAR-AUTOMORPHISM-OBSTRUCTION.md and ../LINEAR-FIXED-PLANE-BOUND.md (2d8c8111546d15932c6cffbca63e734b362c9f4d), and the local host and short-cap classification cited there.

## The rank-two kernel normal form

Let H be an invariant vector host, G its ambient linear symmetry group, and K the pointwise stabilizer of H. The previous proof gives K elementary abelian of order at most nine, and every nonidentity member fixes exactly H. Assume |K|=9. On Q=V/H write g in K as the block matrix [I A_g; 0 I+B_g]. All B_g B_h=0, the map g -> B_g is additive and faithful, every nonidentity B_g has the same kernel W, and A_g B_h=A_h B_g. The maps A_g|W are injective for nonidentity g. As proved in the preceding note, dim W is 2 or 3.

Suppose dim W=3, and split Q=W + F_3 t0. Choose generators z,b of K. Put e=B_z t0 and f=B_b t0. These are independent, since g -> B_g t0 is injective. The map A_z|W is an isomorphism W -> H, so identify H with W by this map. Set L=(A_z|W)^(-1)(A_b|W). For every nonzero pair (a,d) in F_3^2, aI+dL is invertible: A_(z^a b^d)|W is injective and additive in g. Thus L has no F_3 eigenvalue and its characteristic polynomial of degree three is irreducible. The field F_3[L] is F_27. The space W is one-dimensional over that field; use e as field basis and write L as multiplication by alpha. The commutation equation on t0 gives f=L e. Consequently B_(z^a b^d)t0 is identified with w=a+d alpha in the two-dimensional subspace U of F_27. On W, A_(z^a b^d) is multiplication by w.

The group action is therefore
    g_w(h,u,t)=(h+wu+a(w)t, u+wt,t).
Composition gives a(w+w')=a(w)+a(w')+ww'. Hence a(w)-w^2/2 is linear on U. Extend that linear map to all W and subtract its value at u from the coordinate h. This removes the linear correction, leaving a(w)=w^2/2.

All two-dimensional F_3 subspaces of F_27 are equivalent under multiplication by a nonzero scalar. Indeed the order-13 quotient F_27^*/F_3^* acts freely on the 13 planes: a multiplier outside F_3 generates F_27 and an invariant plane would then be a nonzero F_27-subspace. The action is transitive. Scaling u,w by s and h by s^2 preserves the displayed form. We may therefore use the polynomial field F_3[a]/(a^3-a-1) and U=span(1,a) without loss.

## Reduction to an affine cap orbit search

The full invariant short cap has 112 projective directions, of which four lie in H. No short direction outside H has t=0: for u nonzero, the orbit under any nonidentity g_w consists of the three collinear directions represented by (h+jwu,u,0), j=0,1,2. They are distinct even projectively because u is nonzero and wu is nonzero. Thus the other 108 shorts are normalized to t=1. The affine chart has 729 points (h,u), divided into 81 K-orbits of size nine. A cap of the required size selects 12 orbits.

The 81 orbit labels are (u mod U, h-u^2/2). For any two distinct affine points p,q, the third point on their affine F_3 line is -p-q. A forbidden hyperedge is the set of orbit indices of those three points. A union of orbits is an affine cap if and only if it contains no such hyperedge. We deliberately ignore additional restrictions from the four short directions at infinity, so an upper bound for this relaxed problem suffices.

Two independent standard-library exhaustive programs give 324 size-two and 8,208 size-three forbidden hyperedges, and no singleton. The maximum independent orbit count is exactly nine, so at most 81 chart directions, and at most 85 shorts in the entire projective space. This contradicts 112.

cap.py uses integer field arithmetic, invariant labels, all unordered pairs, minimal forbidden triples, and a dynamic conflict-clique coloring bound. cap-independent.py uses tuple field arithmetic, actual orbit expansion, each affine line once, and an increasing-index depth-first enumeration with only the remaining-count upper bound. Its restriction to include orbit zero is valid: translations h -> h+c and the affine transformations (h,u) -> (h+su+s^2/2,u+s) commute with K and act transitively on chart points, hence on K-orbits. It directly expands a maximum witness and checks all distinct point pairs. No randomized pruning, external solver, or timeout is used.

## Exclusion of a nonabelian order-27 group

Suppose |G|=27. Its invariant host H has restriction image of order three, so |K|=9. If G is nonabelian, conjugation on the abelian K is nontrivial (otherwise K is central and the cyclic quotient would make G abelian). Choose generators z,b of K with z fixed by conjugation and conjugation by some t in G sending b to bz. Such a basis exists because a nontrivial order-three automorphism of F_3^2 is a single unipotent block. The case dim W=3 has just been excluded.

For dim W=2, put T=Q/W. Each nonzero B_g induces an isomorphism T -> W. Identify T and W via B_z. Conjugation by t induces invertible maps C on W and D on T, and C B_z D^(-1)=B_z, so in these coordinates C=D. The map B_b is represented by a 2x2 matrix L. Conjugation sends B_b to B_b+B_z, hence C L C^(-1)=L+I. Taking traces gives 0=2 in F_3, impossible. This excludes every nonabelian order-27 group, without an exponent assumption.

Combining this with the separately computed order-nine obstruction (pending publication from the preceding replay packet), the only possible abelian order-27 case would be elementary abelian. For completeness, in that case every nonidentity element has a fixed vector host, invariant under G because G is abelian. Its pointwise stabilizer has order at least nine by the local restriction bound. Any two such stabilizers intersect nontrivially in a group of order 27, so their hosts coincide by the fixed-space theorem. All nonidentity elements would fix that one host pointwise, contradicting the bound |K|<=9. With the order-nine computation, the linear automorphism group thus has order dividing nine. The present note independently excludes all nonabelian order-27 groups, and all rank-two pointwise stabilizers with dim W=3.

## Exact local execution receipt

Python 3.13.5, both commands returned exit code 0 on 2026-12-05 UTC.

    python cap.py
    base edges Counter({3: 8208, 2: 324})
    no infinity restriction (9, 178519, [80, 77, 69, 66, 50, 53, 16, 36, 28])

    python cap-independent.py
    edges {2: 324, 3: 8208}
    maximum 9 nodes 305328 witness [0, 1, 4, 5, 9, 20, 30, 32, 57] expanded points 81

SHA-256 of exact executed sources:
    ae880b1f8e7a4aabcf1869ebe55a75cc2fd00957f005cad2b8ef7bfedec99bd5  cap.py
    92370fc6cf8429c2d5919846f529510c93f126c57527f37057a0e7cb145b024b  cap-independent.py

This is a mathematical and computational obstruction, not Lean-kernel acceptance. Asymmetric translation systems and arbitrary finite linear spaces remain open. No official theorem submission or merge is claimed.
