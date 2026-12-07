# Exact signed neighborhoods of a finite set commuting with the four-mark ball

Let G=SL₂(ℤ), let P=PSL₂(ℤ), and let B={I,S,S⁻¹,T,T⁻¹} be the actual closed signed unit ball. Write π:G→P, b=πB. Suppose A⊂G is nonempty finite and BA⊆AB. Put m=max{|πa|:a∈A} and assume m≥1. For a sign e=± and j≥0 define

    C_e(j) = { σ∈{+1,−1} : σ T^(ej) ∈ A }.

Then every projective element of the outer sphere S_m other than t^m,t^(−m) has **both** its signed lifts in A. Each of the remaining two has at least one. Consequently |A|≥2|S_m|−2.

For every k≥m+2, the FULL physical signed set AB^k can be read from m and these four cusp data. It contains both signs over every element of the projective ball b^(m+k), except possibly the following four projective sites:

| Actual projective point | Signs present in AB^k |
| --- | --- |
| t^(e(m+k)), e=± | C_e(m) |
| t^(e(m+k−1)), e=± | C_e(m)∪C_e(m−1) |

There are no signed points outside that projective ball. In particular there is a constant d_A∈{0,1,2,3,4} such that

    |AB^k| = 2|b^(m+k)| − d_A,       |AB^(k+1)∖AB^k|=2|S_(m+k+1)|.

Each of the five possible deficits is realized. The assumption and conclusion concern the actual four-generator group; they do not presume sign-symmetric A. For m=0, A is a nonempty subset of the center, and its neighborhoods are the corresponding one or two central translates of the true signed balls.

## Force both signs at every outer nonparabolic site

Projection gives bπA⊆πA b. By commuting-finite-sets.md, πA contains the whole projective sphere S_m.

In the reduced C₂*C₃ syllables with r=st, the string for t^j has exactly 2|j| syllables. Each marked rotation contributes at most one and each signed shear at most two. Thus a shortest marking for t^j has length |j| and consists entirely of the indicated shear, with its prescribed orientation. In particular a length-|j| signed representative projecting to t^j must be the actual positive matrix T^j. Every other projective group element has a rotation in every shortest spelling, so either signed lift of it is representable with exactly its projective length: flipping a single rotation sign changes the central sign.

For g∈S_m choose the outward shear sign e at its rotation pair from commuting-finite-sets.md. The full ray g t^(ej) is geodesic for every j≥0. At each new forward rotation pair its inward translation has the other sign. The same separating-pair argument gives successively |g t^(ej)|=m+j and |g t^(ej) s|=m+j+1 for every j≥1. In particular every shortest word to g t^(em) passes through g at step m. For m=1 the one-shear endpoint already has this property; avoiding g would pass through gs and then require at least four marks instead of one.

Now assume g is not a power of t. Both its signed lifts are in B^m. Since πA contains t^(em), the two signed lifts of g t^(em) are both in B^m A⊆A B^m. Express each W as a·v with a∈A and v∈B^m. Its projective height 2m forces both projected factors to have height m along a geodesic. The mandatory prefix gives πa=g, and πv=t^(em). The uniqueness above forces v to be the single signed lift T^(em). Thus W and −W force opposite signs over g in A.

## Exhaust the deep signed balls

Let y have projective radius r≤m. Its right outward shear ray extends it to some a∈S_m with right distance m−r from y. Choose either available sign above a in A. A signed route of at most m−r+2 marks reaches either lift above y, using the two-mark central element if needed. All lie in AB^k.

For m≤r≤m+k, split a shortest spelling of y after m marks. If y is not a shear power and its prefix is nonparabolic, both signs of that prefix are in A. If its prefix is a shear power, its remaining suffix has a rotation; changing its sign supplies both signed endpoints. For a shear power y=t^(er), choose some sign above t^(em) in A and the remaining r−m shears. When r≤m+k−2 there is enough allowance to change the central sign using two additional marks. Thus only the four displayed points require inspection.

For r=m+k or m+k−1 write a putative signed output as a·v as above with v∈B^k. The sum of the **shortest marked lengths in projection** of πa and πv is between r and m+k. The integral projective graph is bipartite (the sign character of reduction modulo 2 sends both s and t to the nontrivial sign), so that sum has the same parity as r. Therefore it is exactly r. The unique all-shear geodesic forces πa=t^(ei), πv=t^(e(r−i)) with 0≤i≤m and r−i≤k. If r=m+k then only i=m occurs; if r=m+k−1 the two possibilities are m and m−1. The signed v cannot acquire an extra central sign with its allowance of at most one mark of slack: any signed spelling has projected parity equal to the geodesic, and at exact length it must be the indicated pure shear. This proves the asserted two cusp choices, including sufficiency by concatenation. All remaining signed matrices have already been accounted for and the count formula follows.

## Finite principal transfer and matrix verification

For the genuine signed congruence group with n≥3, the same statements at radii m,k hold if the projective principal systole exceeds both 4m+12 and 2(m+k). For the outer-sphere conclusion alone only 4m+12 is needed. The relevant projective balls inject as in commuting-finite-sets.md; any equality between the two lifts of an integral projective matrix is determined by its actual sign modulo n. When checking a competing signed word for a pure output, both of its projected concatenations remain within the embedded radius m+k. This gives the two cusp sets upstairs just as over the integers. For the difference formula at k+1 require injection through m+k+1.

The independent integer-matrix verifier tests all 144 possible choices of nonempty sign sets C_+(m),C_−(m) and arbitrary C_+(m−1),C_−(m−1) at each m=3,4. Each is used both with the complete projective ball interior and with every interior point removed apart from the stated cusp data. It checks BA=AB by the literal physical eight left/right multiplication rules, then reconstructs and compares every signed matrix in both actual neighborhoods k=m+2,m+3. In total 576 finite sets commute at one step, all 1,152 full signed neighborhood equalities hold, and all five possible cusp deficits occur. These finite sets illustrate the theorem and the allowed asymmetry. They are not replacements for the registered distance or a proof of its unimodality beyond the established range.
