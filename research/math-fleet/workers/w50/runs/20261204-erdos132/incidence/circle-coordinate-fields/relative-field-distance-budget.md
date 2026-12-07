# Relative distance budget over arbitrary planar subsets

Let B⊆A be any finite set of h≥2 known complex sites, with D_B and D the numbers of their positive Euclidean distances in B and A respectively. Let K₀⊆ℂ be an algebraically closed, conjugation-stable subfield containing B. Write d for the transcendence degree of K₀(A,conj A) over K₀. Then

    2(D−D_B) ≥ (h−1)d + floor((d+1)²/4),
    (d+2h−1)² ≤ (2h−1)² + 8(D−D_B).

This is a relative refinement of W50's earlier intrinsic shape-field theorem 8D+1≥(d+3)². For two normalized base sites the relative argument recovers that inequality. The contribution here is the arbitrary subset B and its actual preexisting distance set, including algebraic control of the exceptional rows. A fixed translation and similarity carry the inequalities about actual lengths to the normalized plane. The field in the relative claim refers to the chosen complex chart.

## Two constraints on a new observer

Let K be a conjugation-stable field containing the coordinates of all current sites. Let p be any further site. Write d_x=|p−x|². For x≠y put a=conj y−conj x, v=y−x, and g=d_x−d_y−x conj x+y conj y. The identity a p+v conj p=g follows by subtracting the two distances. If both d_x,d_y∈K, substitution into (p−x)(conj p−conj x)=d_x yields

    a p² − (g−v conj x+a x)p + x(g−v conj x)+d_x v = 0.

Since a≠0, this is a genuine quadratic over K. Thus for p outside the algebraic closure of K at most one current site can have d_x∈K.

If d_x=d_y, the same identity gives conj p=u p+v₀ for nonzero u=−(conj y−conj x)/(y−x) and v₀=(y conj y−x conj x)/(y−x), both in K. If some d_z∈K as well, then

    u p² + (v₀−conj z−zu)p + z conj z−zv₀−d_z = 0.

Again the leading coefficient is nonzero. A transcendental p can therefore have either an old-valued spoke or a repeated spoke, never both. If three different known sites shared one spoke value, they would be on a positive-radius circle about p; distinct points on a circle cannot all be collinear, and subtracting the three squared-distance equations recovers the circumcenter p linearly over K. Thus every spoke has at most two known preimages for any such p. A second derivation subtracts two bisectors through the same first site. Distinct bisectors have at most one intersection, a point with coordinates in K; coincident bisectors require the other two reflected sites to coincide.

## Greedy relative field tower

Adjoin any p_j∈A outside the current algebraically closed K_{j−1}, then take K_j to be the algebraic closure inside ℂ of K_{j−1}(p_j,conj p_j). The resulting field is stable under conjugation: complex conjugation takes the coefficients of a polynomial over the original stable field to the same field. Stop once all coordinates lie inside. Write w_j=trdeg(K_j/K_{j−1})∈{1,2}; the tower is finite, and its weights sum to d.

At stage j there are at least h+j−1 earlier sites (the entire starting subset and the j−1 earlier observers). Let H be that number. All their prior squared lengths lie in K_{j−1}.

* If w_j=2, even one old squared range would give an algebraic relation between p_j and conj p_j. Any repeated range would give the affine relation above. Hence all H spokes are distinct and fresh.
* If w_j=1 and some range repeats, all ranges are fresh by the circle-plus-bisector quadratic, and each occurs at most twice. This yields at least H/2 fresh values. If none repeats, at most one is old, yielding H−1≥H/2 for H≥2.

The new distances are actual, positive, and disjoint from every prior contribution because their squared values do not belong to the earlier field. It follows that 2(D−D_B)≥Σ_j (h+j−1)w_j. To minimize Σ j w_j at given d, allocate the two allowed weight units to the earliest indices. For d=2r this costs r(r+1), and for d=2r+1 it costs (r+1)². These are floor((d+1)²/4). This proves both displayed inequalities.

Both the coefficient and the quadratic term are attained for an even incremental rank. Starting from any B, add s new complex observers whose 2s real coordinates are jointly algebraically independent over K₀. Each contributes exactly H distinct new lengths, all pairwise distances remain accounted for, and d=2s. This yields equality in the first bound. In any n-site family with bounded rare count R, 2(D−R)≤n−2. Therefore high-density known subconfigurations constrain the number of extra algebraically independent degrees of freedom. In particular if h≥δn with fixed δ>0, relative d stays bounded; if it is unbounded, then R/n is unbounded along that subsequence (and tends to infinity whenever d does).

## Actual unit-circle fields without algebraic closure

For B of size h on the unit circle, the weaker enumeration field K₀=Q(B) is already conjugation-stable because conj x=x⁻¹ for every core site. Three known old-valued ranges imply p∈K itself. Indeed (d_x−d_y)/(x−y)=p/(xy)−conj p, and subtracting the expression for (x,z) gives p from x,y,z and d_x,d_y,d_z by field operations. For each p∉K_j the old-valued sites therefore number at most two. A repeated spoke forces p/conj p=xy∈K_j, so a step with p/conj p outside the field gives h−2 distinct fresh values and requires at most two generators. If p/conj p is inside the field, the step gives at least (h−2)/2 fresh values and requires only one generator. The tower here can use ordinary field adjunction instead of algebraic closure; this stronger form controls strictly algebraic additions as well.

Start with the (h−1)/2 positive ranges pinned at one core site and use w_j∈{1,2} for the generator weight. Then 2D≥h−1+(h−2)Σw_j. For fixed δ and h≥δn, bounded R implies any such tower eventually has total weight at most floor(1/δ)−1. In particular h≥(1/2+ε)n forces K₀ to contain all ambient sites. These are field and spectrum restrictions, not a proof of the unrestricted Erdős minimum.

## Relative constructible-degree refinement

At stage j one may close K_{j−1} only under quadratic extensions inside ℂ. An external observer can then be algebraic of high degree. Such an observer still satisfies none of the monic quadratic identities used above. If its row has neither a stored squared range nor a repeated range, assign weight 2. Otherwise assign weight 1. Every observer of weight 1 generates its conjugate over the existing field: use the affine formula from a repetition, or the identity conj p=conj x+d_x/(p−x) from an old range. A row with a repetition has no old value; a row with an old value has no repetition and at most one old value. The same full weighted row estimate, the exact parity correction and the resulting bound therefore apply to the weight of any such constructible tower. They control algebraic additions that have zero transcendence degree over the base. No choice of a transcendence basis is required for the finite inequality.

A K-defined set can have three equal spokes about an outside observer only if its three sites determine that observer in K. There is a useful algebraic proof of the row bound directly from a repetition. It gives conj p=u p+v, u,v∈K, u≠0. For any two known sites x≠y sharing a value one obtains

    (conj y−conj x+u(y−x))p + (v(y−x)+x conj x−y conj y) = 0.

Both coefficients lie in K. As p∉K, each vanishes. Substituting the first into the second gives (y−x)(u y+v−conj x)=0. Thus every y≠x paired with x equals (conj x−v)/u; every fibre has at most two sites. This computation works for arbitrary initial point sets, including collinear ones.

## Verification scope

CircleFieldStep.lean and CircleFieldTower.lean give the actual ordinary circle cost and tower inequality and identify the complex-squared spectrum cardinal with its Euclidean distance cardinal. ArbitraryFieldSpokes.lean provides the two monic quadratic obstructions and affine bisector formula. ArbitraryFieldRows.lean and ConstructibleRows.lean prove the row and one-generator alternatives. RelativeDistanceBudget.lean proves the sharp integer summation. ConstructibleTower.lean composes those physical row and rank estimates for an arbitrary finite tower of outside-quadratic points and known-site sets. Choosing successive transcendence or constructible closures for a given input, and interpreting the bound as a transcendence-degree estimate, are mathematical consequences; a hosted grade of the finite kernel is recorded independently.
