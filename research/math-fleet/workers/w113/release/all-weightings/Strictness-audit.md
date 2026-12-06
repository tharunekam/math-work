# Strictness in the all-weightings reduction

Write E(x) for unordered edge energy and Q(x)=2E(x). This audit uses the original all-weightings proof body, the original Razborov argument it calls and the four official W110 heavy files. The source identifiers, all graph rows and the independent finite calculations appear in `strict-reduction-receipt.json`.

| Routed case on the original probability weighting | Consequence for an equality analysis |
| --- | --- |
| w(p4)=0 | The positive support maps edge-preservingly into the eight-vertex Andrásfai graph. The full F3 support classification therefore applies. |
| Q(w)≤4/25 | An explicit descending perturbation makes the half strictly cheaper than 1/50, including the equality threshold. |
| Independence α>2/5 | The actual Razborov witnesses have ordered cost at most α(1/2−α) when α<1/2. At α≥1/2 there is a zero-cost half. Both alternatives are strict. |
| Independence α=2/5 | Approximation from α<2/5 passes to the closed numeric cells with the **same original weighting** in the limit. Their closed-cell equality eliminations cover this boundary. |
| w(p4)>0, high density, α<2/5 | A graph automorphism sorts the exterior weights, then core pentagon mass ≤1/2 enters W113 light and >1/2 enters W110 heavy. The automorphism preserves energy exactly. |
| A threshold crown, or a W110 native crown in cells 2,3,10,16,17,18,19,26 | Unordered cost ≤49/2500, strictly below 1/50 by 1/2500. |
| Other W110 heavy cells | Apply the positive original affine certificates on their actual cones. Their equality tests form a separate finite check. |

## The low-density boundary

Start from s=w/2. If w has no positive-weight edge its energy vanishes. Otherwise for an edge ij with w_i,w_j>0 set b=min(w_i,w_j), and choose one of the two feasible halves s±(b/2)(e_i−e_j). Taking the sign opposite to d_i(w)−d_j(w) gives

$$
m(w)\le \frac{E(w)-b^2-b|d_i(w)-d_j(w)|}{4}<\frac{E(w)}4.
$$

The source threshold E(w)≤2/25 therefore gives strictness even at equality. In particular, the source's use of a weak inequality costs no information for equality classification.

## The independence threshold

The upstream lemma `continuous_razborov_two_fifths` chooses a maximum independent set I of mass α. Between 2/5 and 1/2, its explicit comparison is Q(s)≤αr, r=1/2−α. The slack 1/25−αr=(α−2/5)(α−1/10) is positive for α>2/5. This applies irrespective of which fractional selector the proof returns.

At α=2/5 put r=1/10. Let R₁ contain the vertices outside I with d_I(v)>α/2 and put R₀=V−(I∪R₁). Let β be the largest mass of an independent J⊆R₀. In the branch β<r, the cross energy e₁ between I and R₀ satisfies e₁≤αβ<αr: the R₀-neighborhood of each x∈I is independent. The original algebraic combination `hcomb` multiplies αr−e₁ by 2r₁m₀²>0, where r₁=1/2−w(R₁) and m₀=r+r₁. If both original witness costs were at least αr, all other terms would be nonnegative, contradicting the nonpositive right-hand side. At least one is strictly cheaper. In the β≥r branch, take I plus (r/β)J. Equality requires d_I(v)=1/5 at every positive vertex of J. Thus possible equality already imposes a split of I into two exact fifths.

There is also a direct way to handle the entire boundary by a finite closed-cell certificate. The integer weighting q=(1,3,3,1,3,4,4,3,4,4,3,1,1) has total 35. All 177 independent sets have q-mass at most 12, attained by 13 neighborhoods. Every automorphism fixes this weighting. If w has α=2/5, the weights wₑ=(1−e)w+e q/35 have α(wₑ)<2/5 for every 0<e≤1. If the original ordered density is strictly above 4/25, it remains above for all sufficiently small e by continuity. A fixed exterior sorting permutation works for w and wₑ. If the core has mass exactly 1/2, q has core mass 11/35, and the one-sided perturbation enters the light case. At a strict core inequality it remains on the same side for sufficiently small e.

The complete proof tree is finite. From any sequence e→0 take a subsequence in one leaf. Its weak linear admissibility and split rows hold at w, as do its box constraints and the continuous quadratic identities. For normalized endpoint leaves each physical half and cost is an affine or quadratic expression, respectively. Crown conclusions have the uniform margin given below. An equality analysis covering the **closed cone** at each affine leaf therefore covers α=2/5. This argument asserts strictness there only after the closed-cone equality test returns it.

## The fold, symmetry and exterior hypotheses

When p4 has zero mass, the source fold on flat vertices 0,…,12 is (0,0,1,1,0,2,3,7,4,5,6,6,7). Relabel its eight outputs by (0,4,3,7,5,1,6,2). Every positive original edge then maps to a difference 3, 4 or 5 modulo 8. The existing weighted F3 argument and its equality conditions therefore apply directly. The four original exterior positivity hypotheses and the two original exterior mass upper bounds were never used in the normalized proof body; none creates an additional boundary to audit.

For p4>0 one of eight actual automorphisms gives w₁≤w₀, w₃≤w₀, w₄≤w₃ on the exterior labels. The source pulls a half back by the inverse permutation and proves equality of the two ordered sums. Ties among exterior weights preserve every strict estimate. The two possible images of the original core pentagon have flat masks 31 and 7312. Both can be genuinely heavy: assign per-vertex masses (5,9,24,5)/100 on the orbit sets {0,3,11,12}, {1,2,7,10}, {4}, {5,6,8,9}, in that order. Each core image has mass 52/100, independence is 39/100, and E(w)=1704/10000. A relabeling argument alone cannot discard the heavy case.

## The strict crown margins

The actual H2 threshold router invokes the crown whenever its isolated independent block has mass u≥11/50 and the total crown support has mass at least 1/2. The helper accepts the looser 109/500 threshold, while this route supplies 11/50. Select all the isolated mass and complete the half on the two independent sides of the crown. Their total selected mass is 1/2−u. The physical unordered cross energy is at most one quarter of its square, hence at most 49/2500. The eight shared native H2 crowns use this same estimate with the isolated set {p3,t0,t3} and singleton sides {p2},{p4}. At the helper's weaker threshold alone the corresponding upper bound is 19881/1000000, also strict.

## Source provenance

The original canonical reduction is `reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.lean` at upstream cf897bde0934deb069a1b2205766a03c07f71a5c. The normalized fixed-graph theorem is at W113 3ab7f0fbd54f4be3f1a382844b54e1909207a270. The heavy source cohort is the clean fork ef410961f6459cfd6e96d432b01d75a29b86fe0a; its existing heavy theorem is natively verified in run 47512451845. The exact heavy data may be read independently at W22 b97f0204e76b1b4894d284a02754cca86b15787b in `vega13-exact-32-v3-20261204T100538Z.tar.gz` (Git blob 9fdda46e5193c071455261d9ac9d6f0cd8e13dce). The numeric equality decisions for those weighted cones and the mathematical strictness arguments in this note are distinct pieces of the eventual classification.
