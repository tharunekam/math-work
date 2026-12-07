# The whole independence boundary of the remaining Vega16 price cones

Let the original twelve occupied sites be drawn from 1,2,3,4,5,6,7,8,9,10,12,14 in the original sixteen-vertex Vega graph. I denotes the independent set {3,4,5,8,10}. On either remaining original closed price cone use A=w(I)=2/5−t, with t≥0 and r=1/2−A=1/10+t. The labels of the price cones are 2 and 34 in the 668-owner forest. The theorem applies to arbitrary nonnegative real weights in the cones, including their boundary. All energies below are unordered.

**On the entire threshold face t=0, a weighting has minimum half energy exactly 1/50 if and only if its positive induced graph is a complete five-cycle blow-up with each class of mass 1/5.** The 204 and 422 extreme rays are obtained directly by filtering the verified complete generator sets using the nonnegative functional t. Only three independent-set fills and five original Vega13 morphisms are needed.

On flag 2 choose J={1,2,12}, let j=2. On flag 34 choose J={2,12}, j=2, and on its tied successor use J={6,12}, j=6. Each J is independent and disjoint from I, w(J)≥1/10 throughout its declared face, and every active d_I(k) for k in J is at most 1/5. Filling I plus 1/10 proportionally from J gives the required half. Equality forces either w(j)=0 or d_I(j)=1/5. Each condition restricts all participating extreme rays to its own face, because all rays are on the same weak side of the respective equality. The flag-2 successors have physical masks 22522 and 22510. The flag-34 successors have masks 22522, 22462 and 22510. Each full mask maps edge-preservingly to the authentic thirteen-site graph. The prior equality theorem applies to every weighting on every one of these cones, including arbitrary subsets of their supports. Complete balanced five-cycle blow-ups attain 1/50 by the five-class half calculation.

## Bounds throughout both original cones

Write b_i=w_i, x=b_5+b_8, y=b_3+b_10 and z=b_4, so x+y+z=A. The I-neighbor prices of sites 2 and 6 are x and y. The prices of 1 and 6 sum to A; the price of 1 is x+z. The prices of 12 and 14 also sum to A; both are at least 1/5−2t by the original flag guard. A half containing I and filled inside just one independent J outside I pays precisely the weighted sum of the I-neighbor prices of the selected mass in J.

* In flag 2, b_2≤r. The original true rays verify b_1+b_2+b_12≥r and the same with 14 in place of 12. Sites 1 and 12 have price at most B=1/5+t because their complementary prices are at least 1/5−2t. Site 2 has price at most B−b_4. Select all of site 2 and complete r from the other two vertices of J={1,2,12}. The cost obeys
  **m(w)≤1/50+3t/10+t²−b_2 b_4.**
* In flag 34, b_2,b_6≤r. Each of the four independently selectable pairs with one site from {2,6} and the other from {12,14} has total capacity at least r at every one of the 1,348 original rays. Select all of the cheaper site of 2 and 6, filling the balance at the cheaper site of 12 and 14. The two prices are at most (A−b_4)/2 and A/2. This yields
  **m(w)≤1/50+3t/20−t²/2−b_4 min(b_2,b_6)/2.**

These bounds give explicit useful widths near every positive weighting of the threshold. For example, fix η>0 with b_2,b_4,b_6≥η. In flag 2 one may take every t satisfying 3t/10+t²≤η². In flag 34 one may take every t satisfying 3t/10−t²≤η². Strict inequalities in the respective products give strictly sparse halves. At t=0, every full-support weighting is strictly sparse by either bound.

Flag 2 also has a complementary estimate. Select the cheaper of sites 12 and 14 as an independent companion for either of sites 1 and 6. All four pair capacities are at least r. Put s=d_I(1)−A/2, g=min(b_6,r). The completion using {1,2,12 or 14}, taking all site 2, has cost at most r A/2+r max(s,0)−b_2 b_4. If s>0 the completion using site 6 and the cheaper companion, prioritizing site 6, costs at most r A/2−sg. Comparing these two estimates gives
**m(w)≤r A/2−b_2 b_4 g/(r+g).**
For s≤0 the first estimate suffices. In particular only a neighborhood of the folded supports remains outside these analytic selectors.

## Uniform extension even when a boundary coordinate vanishes

There exists a single ε>0, independent of all twelve weights, for which the same weak bound and equality characterization hold on t≤ε in both cones. To see this, exclude weightings having five disjoint completely cyclically joined classes each of mass greater than 1/6. Such a thick core already has the bound and the equality characterization by the registered theorem of ab193554dc168e53c14ac59281f02310ee8cff73. The strict radius is available since 1/6>19/115. The remaining capacities form a compact subset in each closed price cone. Their minimum sparse-half energy depends continuously on the capacities. A sequence of failures approaching t=0 would limit to a threshold equality weighting on this compact subset. Its five complete classes each have mass 1/5, contradicting the exclusion.

For continuity, an old half can be clipped to the new capacities and then completed greedily to mass 1/2 from their unused space. The L1 distance between the old and adjusted halves is at most twice the capacity L1 change, and edge energy is continuous. The reverse comparison gives continuity of the minimum.

The elementary effective bound in `Uniform-slab-separation.md` makes ε a specified rational constant even for weightings with arbitrarily small positive coordinates. Its scale is much smaller than the directly computable product bounds above.

Run `python verify_whole_independence_boundary.py` to replay the exact generator tests and all three boundary splits. Source inputs are the authentic 1,087- and 1,348-ray cone packets and the physical Vega13 equality theorem at c4ab6fac075b0885dd570397eb5a604dc8658514, Git blob 64e92b6e300ca963f58f6c3ecfdf475ed98369f5. This analysis concerns the twelve-site hard support; it does not assert a sparse half everywhere in either open price cone.
