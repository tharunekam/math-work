# Quotient-cell difference-vector refinement

Use the row-column setup of ROW-COLUMN-COLLISIONS.md. For pair i,j let I,J be its row and column ideals and H=I∩J their common ideal. Partition A_i and B_j into occupied residue classes modulo H with sizes a_alpha,b_beta and counts U,V. These classes are observable from the physical coordinates. If differences b-a and b'-a' agree modulo H, then a-a'≡b-b' modulo H, with the former in I, latter in J. Since H⊆I,J, the common congruence implies a-a'∈I∩J=H and b-b'∈H. Hence the class pair (alpha,beta) is uniquely determined by the difference residue modulo H. This holds for translated cosets as well as homogeneous ideals.

Each class pair contributes at least a_alpha+b_beta-1 distinct vectors by a generic linear ordering; different class pairs contribute disjoint vectors. Summation yields the exact lower bound

  |B_j-A_i| >= V*m_i + U*n_j - U*V.

Also any fixed difference has multiplicity <= min(max_alpha a_alpha,max_beta b_beta). Combine these two bounds with the earlier geometric cap and the generic chain bound, taking the maximum per pair. Substitute into the scalar-label incidence inequality. This improves the earlier cap without requiring knowledge of actual vector coincidences, but uses actual coset occupancy, not an a priori density or universal asymptotic theorem.

If both sides are spread over at least a fixed positive fraction of their cardinalities in quotient classes, the bound is quadratic in that pair's cardinalities. When all mixed displacements are injective, U=m_i and V=n_j suffices but is not necessary; the new bound equals m_i*n_j if either side has every point in a distinct residue class. At the other extreme U=V=1 recovers the ordinary chain lower bound.

The exact test classifies a point z using both coordinates of z*conj(h) modulo N(h), where h generates H. Equality of those residues iff z-z' lies in hE, since (z-z')/h=(z-z')conj(h)/N(h). BigInt avoids overflow at sixteen-prime products. The second replay checks every actual mixed displacement class and verifies the unique class-pair decoder. This is same-worker independent arithmetic, not external review.

Executed 98329 mixed edges; 12 strict cell lower-bound improvements and 3 strict integer scalar bound improvements in 11 scopes. The construction search still loses to compact controls and does not give little-o.
