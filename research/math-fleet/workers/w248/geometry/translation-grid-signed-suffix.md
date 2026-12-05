# Sheetwise square-grid comparison for consecutive original signed spheres

Work directly in SL₂(Z/n) with the registered signed word distance and sphere H_d of size g_d. Left and right multiplication by the positive translation T commute. On any of their joint orbits use the square-grid directions L_T,L_T⁻¹,R_T,R_T⁻¹. For F=H_d, connect two selected points of the same orbit if their square-grid distance is at most two, and call the resulting pieces components. The one-step grid exteriors of different components are disjoint. Every exterior point is at original rank d−1 or d+1, because left and right multiplication by a marked generator each change word distance by at most one.

When the component together with its one-step exterior admits consistent integer grid coordinates for all steps out of a selected vertex, let a,b be its two checkerboard populations. Define

    V(0)=0,        V(j)=j+ceil(2√j)+1 for j>0,
    B(a,b)=max(0,V(a)−b)+max(0,V(b)−a).

Assign this component the lower bound B(a,b). For any exceptional component where the grid folds, its actual exterior can be counted entirely from the selected matrices and their translations. Write L_d for the sum of these lower bounds. Then, taking g_(D+1)=0 beyond the diameter,

    g_(d−1)+g_(d+1) ≥ L_d.

No information about g_(d−1) is needed to compute L_d. At the final rank L_D≥g_D proves genuine terminal descent. At earlier radii L_d≥g_d+g_(d+1) certifies the individual consecutive comparison. If L_d≥2g_d on every rank in a suffix ending at the diameter, the whole suffix strictly descends: g_(d−1)−g_d≥g_d−g_(d+1) propagates backward from g_D>0.

One may add distinct exterior rotation candidates entering vacant lower-left sheets. Let C_d be the set of lower-left residues of the selected signed matrices. Every grid candidate keeps its originating c, so none of them can have lower-left entry outside C_d. Take left and/or right S,S⁻¹ neighbors of selected points with new residue outside C_d and count the union of the new matrices, once per matrix. Adding this count to L_d is always valid.

## Component-size tests independent of the total population

A flat component of m≤12 selected matrices always contributes at least m. A flat component of m≤4 contributes at least 2m. Thus if every terminal component is flat and has at most 12 points, signed terminal descent follows without a bound on the total number of terminal matrices. A suffix of flat components each of size at most four satisfies the strict entire-suffix conclusion. Folded components meeting the same respective lower bounds by their actual exterior count can be included. These are sufficient tests for the *actual original signed* graph. The constants 12 and four cannot be increased using only the flat component's size. An integral radius-two diamond has 13 points and exterior 12, and a radius-one diamond has five points and exterior eight. These test shapes concern the square-grid bound; they are not claims of realized violating word spheres.

To verify B, rotate and rescale the integer grid using u=i+j,v=i−j. Points with u,v even occur on one copy of Z² and those with u,v odd on another. One-step neighbors from one parity class to the other are the four corner shifts of a unit square. For any nonempty finite A⊂Z² with j points in r nonempty rows and c nonempty columns, horizontal addition of the two offsets 0,1 adds at least r points. Its x-projection now has at least c+1 points. Vertical addition of 0,1 therefore adds at least c+1 more. Thus |A+{0,1}²|≥j+r+c+1≥V(j), using rc≥j. Omit the other parity's b occupied targets and take the positive part; then interchange the two parities. The two exterior contributions are disjoint. This proves B(a,b). The two finite ranges just stated follow by substituting a+b≤12 in the integer expression (also exhaustively checked in the executable).

A component is flat if one can assign coordinates on the component and its exterior satisfying each of the four labeled steps from every high. On an actual abelian translation orbit, equal integral coordinates automatically give equal matrices. The checker starts at one high, follows all high-to-neighbor incidences and their reversals, and detects any inconsistent coordinates for the same matrix. It uses the four marked labels even if some coincide at small or exceptional orbits. A sufficient a priori condition for size m is that the stabilizer lattice of the orbit have no nonzero vector of ℓ¹-norm at most 4m−2: every selected point has a path from the anchor of length at most 2(m−1) and every one-step neighbor has a path of length at most 2m−1. For a signed matrix [a,b;c,d], L_T^i R_T^j changes those two diagonal entries to a+ic and d+jc. Thus n/gcd(n,c)>4m−2 suffices. For c=0, the whole orbit consists of varying b in the upper triangular matrix, with both directions given by the two residues a and d.

## Physical range and two actual failures of translations alone

Recomputing original distances from the four actual signed matrices gives 98 odd levels 5,…,199 and their last four occupied ranks (392 comparisons). At 96 of those 98 terminals the square-grid bound already certifies g_D≤g_(D−1). At the other two it fails even with the *exact* translation exterior. Both residuals are genuinely resolved by the disjoint rotation-sheet rule.

| n | D | g_D | g_(D−1) | exact left/right T exterior | additional vacant-sheet rotation points |
|---:|---:|---:|---:|---:|---:|
| 167 | 36 | 12 | 88 | 8 | 24 |
| 191 | 37 | 12 | 72 | 8 | 24 |

At both levels all 12 terminal matrices have c=0 and form four folded components of three. The augmented lower bound is 32. Across all 392 comparisons, the structural sum plus the explicitly recorded two terminal supplements certifies 367 individual comparisons by comparison with g_d+g_(d+1). In 160 cases the grid sum by itself is at least 2g_d. Finite data have not been substituted for an all-level hypothesis: a general proof that every true terminal sphere meets an applicable arithmetic or grid comparison remains open.
