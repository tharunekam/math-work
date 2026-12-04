# Formalization map: deleting mass at most 1/300 to C5

This is a dependency and proof-design document for the independently checked pooling argument. No new Lean declarations are claimed here. The target upstream theorem remains unverified.

## Proposed public interface

Use a finite vertex type V, a decidable symmetric irreflexive triangle-free relation R, nonnegative w : V -> Real with total one, a bad Finset B, and a proposed label g : V -> Fin 5 on the good complement. Require R(x,y) -> C5Adj(g(x),g(y)) for good x,y; the label on bad vertices is ignored. For each nonconsecutive good pair obtain the independent-set mass bound <=2/5 from the existing target hypothesis. Assume mass(B)<=1/300. Produce a bounded fractional half f with ordered Q_R(f)<=1/25 and use the already kernel-verified fractional rounding to produce an exact upstream mask/pivot.

Do not formalize completeness of the 175 Vega homomorphism catalog as a prerequisite. A single supplied coloring and omitted-weight inequality suffice. If actual weights are symbolic, the graph-specific endpoint can be a disjunction over the 175 checked colorings, or an existential graph-label witness; the general theorem has no dependence on enumeration.

## Use existing blocks

* MathFleetC5Clip.sum_fin5, pair_slack_sum, class_mass_shift, class_mass_clip already express the good-class clipping algebra. The class_mass_clip Fin literal normalization repair is in immutable blob 110dcd2db17302865ce3104166aa81d480246d58. No new proof of the tight class-mass estimate is required.
* Reuse the five-type, ten-choice C5 incidence definitions for full pairs and alternating pivot class from MathFleetC5Incidence, or the equivalent Fin5 × Bool signatures. MathFleetC5Clip.mean10/exists_ten_cost_le already provide mean-to-one-witness selection. Their literal-cycle graph-specific selection lemmas are not premises of this template proof.
* Reuse nonnegative weighted cross-sum and finite fiber-sum algebra from existing C5Energy/IndependentFill when definitions match. The sole genuinely new graph inequalities below are neighborhood-product charging, bad-bad sharing, and transferring template average to actual energy.
* MathFleetFractionalRounding.half_to_mask implements the final conversion; avoid a second proof of rounding or a new custom axiom.

## New block A: weighted cross sums and missing-good accounting

Define good class fibers G_i = {v | v notin B and g(v)=i}; define y_i as their w masses. Define class deficit M_i over G_i × G_(i+1), with summand w(x)w(y) for not R(x,y), and M=sum M_i. This counts each unordered consecutive class pair in exactly one cyclic direction. Using products of sums, for every b in B define n_i(b)=mass(N(b) intersect G_i) and prove n_i(b)n_(i+1)(b)<=M_i. Expand each product to a double sum. If both endpoints neighbor b, triangle-freeness forbids their edge; in every other pointwise branch the left summand is zero. Nonnegativity handles zero-weight endpoints.

Risk: mixing ordered/unordered factors. Keep M_i oriented by class i -> i+1, while ordered Q uses both orientations. Do not use Sym2 or an arbitrary vertex order. For total bad-bad unordered mass use one half of its ordered double sum. Symmetry gives a clean sum-swap proof of its double-counting identity.

## New block B: assignment and the three-charge scalar lemma

For a single bad vertex b, choose x maximizing n_x among the nonempty Fin5. Choose y=x+2 if n_(x+2)>=n_(x+3), else x+3; let z be the other of these two. Define assigned class c=x+1 in the first case and c=x-1 in the second. Its two legal good neighbors are exactly x,y; illegal types are x-1,x+1,z. Prove these finite type descriptions by ordinary decide/fin_cases, independent of weights. No uniqueness is required: ties may use either allowed choice; if all neighbor masses vanish, choose any maximizer.

Set l=(y_x-n_x)+(y_y-n_y), H=n_(x-1)+n_(x+1)+n_z. This notation uses y_i for good class mass and y for one chosen index. Prove H<=54M+(4/25)l for nonnegative n and M_i using the three cases in the full derivation. Scalar threshold h=1/54:
1. n_x<h: H<=3h, l>=2(59/300-h).
2. n_x>=h>n_y: h(n_(x-1)+n_(x+1))<=M_(x-1)+M_x; n_z<=h<=(4/25)l.
3. n_x,n_y>=h: additionally h n_z<=M_(y,z), with the three charged adjacent pairs distinct.
The positive threshold allows multiplication by 54 instead of division by possibly zero n_x or n_y. A compact scalar helper of the form h*a<=m -> a<=54m via linarith isolates this. The lower/upper products can use mul_le_mul_of_nonneg_right or nlinarith with mul_nonneg.

Sum the pointwise inequality with w_b to get illegal bad-good mass <=54eM+(4/25)L for L=sum_B w_b*l_b. Prove missing legal bad-good mass equals L by expanding y_i-n_i as its nonnegative complementary edge sum, not by dictionary-level assertion.

## New block C: illegal bad-bad edges

For a bad-bad edge uv with equal or distance-two assigned types, finite C5 geometry gives at least one shared legal good-neighbor class j. From triangle-freeness, for each good x in G_j the indicators of adjacency to u and v sum to at most one. Sum to obtain n_j(u)+n_j(v)<=y_j, hence l_u+l_v>=y_j>=59/300. Multiply by w_u w_v and sum the ordered illegal bad-bad edge relation. Swap its two coordinates and use relation symmetry to identify the two terms. For each v, actual illegal bad-neighbor weight <=e, giving (59/300)*(2U)<=2eL and U<=L/59. This proof does not divide by e,L,or M.

Combine the disjoint good-good / bad-good / bad-bad categories using positivity. Illegal good-good mass is zero by the supplied homomorphism. Total illegal unordered mass I <= (9/50)(M+L). Total missing legal unordered mass is at least M+L; ignoring missing legal bad-bad edges only weakens the estimate.

## New block D: ten template halves and energy transfer

Extend g to the reassigned bad vertices; X_i is total mass of the resulting class. Prove X_i=y_i+e_i, where 0<=e_i, sum e_i=e; X_i in [59/300,62/300] and each full pair S_i in [2/5-2e,2/5+e]. Then residual r_i in [29/300,32/300]. All denominators X_p>=59/300>0. A two-line division lemma gives simultaneously 9/20<=r_i/X_p<=3/5 without any literal-weight assumption.

For each (i,b) set a_k(u)=1 on types i,i+2, r_i/X_p on pivot type p, 0 elsewhere. Fractional vector f_k=w*a_k is pointwise bounded and has mass exactly1/2. For the ideal complete C5 template, summing by class gives Q_ideal=2r_i*X_h. Average all ten and use sum S_i=2 to prove mean Q_ideal=1/25-(1/5)sum(S_i-2/5)^2. This identity does not assume reassigned classes independent in the actual graph.

Use a 25-case finite count lemma for ordered type pairs x,y: consecutive types have two full/pivot and no other appearances; equal types have four full/full and two pivot/pivot; distance-two types have two full/full and two full/pivot. Consequently averaged coefficient 2a_k(x)a_k(y) is >=9/50 on legal pairs and <=1 on illegal pairs. No comparison of variable pivot fractions across different k is needed. A generic averaged-graph comparison theorem can be stated with unordered sums as half the symmetric ordered sum, canceling the factor2. Its pointwise proof partitions actual/template edges into both, template-only, actual-only, neither, applies coefficient bounds, and multiplies by w_u w_v>=0.

Conclude mean Q_actual<=1/25-(9/50)(M+L)+I<=1/25. Apply mean10's selection statement and the verified rounding. This block is independent of the local accounting blocks except through the one inequality on illegal/missing mass; it can be checked separately.

## Degenerate and zero-weight stress audit

* e=0, including B empty: all terms involving bad mass vanish. The proof reduces to a weighted subgraph of a C5 blow-up, for which the ten ideal halves suffice. No division by e occurs.
* A nominal good fiber may contain only zero-weight vertices only if the hypotheses are inconsistent: the proved lower bound y_i>=59/300 rules it out. This is a consequence, not an input. Reassigned type mass X_i can never vanish.
* Individual good or bad vertex weights may be zero. They contribute zero to every finite sum; arbitrary tie-breaking at zero-weight bad vertices cannot change mass or energy.
* A bad vertex with n_i=0 for all i uses branch 1. A bad vertex having ties at the threshold uses either maximum and the appropriate >= branch; the charged class pairs remain distinct numerically.
* M=0: the three-charge proof still works without division by M. If both selected n values are positive, illegal good neighbors vanish in branch 3. If L=0, the bad-bad bound gives U=0; no division by L occurs.
* The missing good-good term M_i may be zero and individual classes may have no actual edges at all. Template average uses class masses only; extra missing edges improve the final estimate.
* Missing legal bad-good mass L is computed with the original good y_j, not the reassigned X_j; this is essential for the disjoint double count. The pivot feasibility later uses X_j only after y→X bounds are derived.
* Distinguish loop-free actual graph from same-type pairs: identical vertices never contribute actual edges; nontrivial pairs of vertices of the same assigned class are illegal and have the bounded sampling coefficient. The template has no same-type edge or loop.
* The finite enumeration is only to supply positive witnesses on Vega; correctness does not depend on proving any other subset non-homomorphic. For graph-specific uses validate every chosen coloring edge-by-edge, including vertices with zero incident weighted mass.
