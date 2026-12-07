# Finite mass reduction for a fixed number of nonsingleton unit sheets

Let n be odd. Consider an original terminal sphere with k>0 nonsingleton nonzero lower-left labels K, all units. The number k is even by D-conjugation. Other nonzero labels may be arbitrary singletons. Allow arbitrary triangular populations whose diagonal row labels a satisfy a⁻¹ outside all occupied nonzero sheets. Let M be the total nontriangular population. Set

    A=2k²(k+1).

If φ(n)≥A+2k, failure of the terminal-descent comparison implies

    M ≤ 2(A/4−1)².

In particular, for each fixed k, sufficiently large total nontriangular mass always gives actual terminal descent independently of the configuration of the marks. Since φ(n)≥sqrt(n) for odd n, levels below the displayed totient threshold belong to an explicitly bounded finite range. The elementary estimate follows by multiplying φ(pᵉ)²/pᵉ=p^(e−2)(p−1)²≥1 over the odd prime powers of n.

**Exterior accounting.** A singleton nonzero sheet u consists of the origin (a,d)=(0,0) with determinant requiring u to be a unit. Its four bilateral translation neighbors are all distinct in that sheet, and its right S image is triangular with reciprocal diagonal label excluded by the triangular separation. Right S also pays each separated triangular point in a vacant sheet. These right images and translation neighborhoods are disjoint.

For a heavy source g=[[a,b],[c,d]], c∈K, reserve its right S image when d∉K; this also works for d=0 (its new row is −c⁻¹, excluded from the triangular support) and for singleton destination u (its new bottom-right ±c excludes that singleton's closed translation neighborhood). Independently reserve its left S image when a,b∉K∪{0}. Its lower-left a is outside the heavy and triangular sheets. In a singleton destination its upper-left −c excludes the closed translation neighborhood. It cannot equal an already used right rotation: these have either bottom-right in K, bottom-right zero, or lower-left zero. All left images are injective.

A heavy point missed by both rules has d∈K and either a or b in K∪{0}. For each fixed c,d∈K there are at most 2(k+1) such matrices: determinant one gives b=(ad−1)/c if a is known and a=(1+bc)/d if b is known. Thus at most A source points are missed across all heavy sheets. Some other sources have both disjoint rotations available. In particular, terminal descent is established if the total same-sheet translation exterior has at least A points, or if sufficient double-rotation points pay any remaining deficit.

Assume from now on that the total translation exterior T is smaller than A. Parametrize any unit sheet by its pair (a,d). The sphere symmetry g↦Dg⁻¹D exchanges a,d. Thus, if there are P_c nonempty rows on sheet c, all its points lie in a P_c-by-P_c square. Also P_c=P_(-c). Every partially occupied row contributes at least one point to its right translation exterior, and at least two unless it is missing just one position.

If some heavy sheet has a full row, the interchange of coordinates forces all its n rows to be nonempty. Fewer than A can be partial. Among its full rows there is therefore a unit a outside K: at least φ(n)−(A−1)−k≥1 such rows exist under the hypothesis. In that full row d ranges over all residues and b=(ad−1)/c does so bijectively. At least n−2k−1 of these points have d∉K and b∉K∪{0}. The a label is already outside K∪{0}, so each supplies both disjoint rotations. Since n≥φ(n)+1≥A+2k+1, these surplus points cover all A possible missed sources. Hence a failed comparison can have no full heavy row.

A heavy row missing only one position would similarly force at least n−1 nonempty rows. Without any full row these contribute at least n−1≥A right-translation exterior points, contradicting T<A. Every active heavy row thus pays at least two. If s is the number of singleton nonzero points, this gives

    4s + 2Σ_(c∈K) P_c ≤ T ≤ A−1.

Choose one label per opposite pair and set P=Σ P_c over those representatives. Then s+P≤A/4−1, using integrality and the fact that A is divisible by four. The total heavy mass is at most 2Σ P_c²≤2P². Consequently M≤s+2P²≤2(A/4−1)², as asserted. The estimate is explicit rather than optimized.

If separated triangular reciprocals are allowed to coincide with singleton labels, each singleton's four translation neighbors pay for itself and the at most three triangular exceptions it receives. The same proof, omitting the term 4s in the final budget, bounds the total heavy mass by 2(A/4−1)². In that version only heavy mass is bounded in a possible failure; the singleton population can already have spent its own surplus.
