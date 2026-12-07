# Fixed carriers for charts with compatible two-sums

Let X₁,…,X_r be ordinary B₃ sets in F_q³. Assume that for every a,b, no native nonzero difference of X_b is a proper signed value x₁+x₂−x₃−x₄ of X_a whose positive and negative supports are disjoint. Repetitions on the same side are allowed. This holds for translated subfamilies of one common B₃ field parent. Only these mixed pair and singleton differences are constrained: no hypothesis about arbitrary triples across three charts is used. Allow also ℓ arbitrary exceptional field lines.

For any finite set P of field points let B be the number of unordered pairs whose difference lies outside all chart differences and exceptional lines. By discarding at most 1+sqrt(2B)+sqrt(2rB) points, the remainder lies in a union of

* at most two signed translates of each chart X_a, and
* at most ℓ(r+1) affine lines in the exceptional directions.

These covers are fixed on P and work for any subset of it. In particular on every full physical digit box the **same** covers apply to all smaller prefixes, even with many charts. Only the input P and the orientations are used to choose them. For r=0 the direct line argument suffices.

## Two choices of a point per neighbourhood

If P is nonempty, choose an anchor with at most 2B/|P| bad neighbours. The anchor and its bad neighbours cost at most 1+min(|P|,2B/|P|)≤1+sqrt(2B). Assign every other point one allowed colour relative to this anchor. Points given a line colour already lie on one of ℓ lines. For the s_a points given colour a, assign the unique ordered X_a endpoints (x,y) of their secant differences from the anchor. Let e_a be the number of bad pairs within this subset. If s_a>0, fix a representative there with at most 2e_a/s_a bad neighbours in the subset.

For any other point of the subset good relative to that representative, its secant shares a head, shares a tail, or the point lies on an exceptional line through the representative. In fact the two endpoint pairs labelled (x,y),(u,v) have mutual difference (x+v)−(y+u). If they share neither head nor tail, their positive and negative supports are disjoint since x≠y and u≠v as well. The mixed hypothesis prevents this value being a native difference of *any* allowed chart. It can only be good by belonging to a line. The head and tail classes are contained in a translate of −X_a and +X_a respectively, while the remaining classes use at most ℓ lines. The representative itself belongs to both endpoint classes. The further deletions cost at most ∑ min(s_a,2e_a/s_a)≤sqrt(2r ∑e_a)≤sqrt(2rB). This proves the assertion with no Ramsey-number loss.

## A quantitative lower bound on the number of charts

Use the setting of PhysicalChartEndpointMoment.md. There are O_C(1) physical digit boxes. A fixed chart copy contributes at most S_t(X_a) where t=min(q,ceil(2+H/b²)). A line contributes O(q^(1/3)) because the ordinary ambient row is B₃. Thus with B_q the number of genuine exceptional native gaps through q³, at every H≤q³,

    N_A(H) ≪_C 1+sqrt((r+1)B_q)+ ℓ(r+1)q^(1/3)+∑_a S_t(X_a).

One may also fix the full-prefix covers first: apply the deletion theorem to each full box, then restrict its surviving sites to [0,H]. Each exceptional gap is charged at most once within the true row by native uniqueness; summing over the bounded number of boxes changes only C. The signed translations selected in each box do not depend on H.

Suppose a cubic-priced infinite row has exact native coverage at q, and that each chart satisfies ∑_z m_(a,z)^(3/2)≤Mq for a uniform constant M. Then the number r+ℓ of charts and lines is at least a constant times (log q)^(2/3) for large q. To prove this, assume contrariwise r+ℓ≤c₀(log q)^(2/3), with small c₀. The error 1+ℓ(r+1)q^(1/3) is negligible compared to q^(2/3) already at H=q². For a positive constant times log q dyadic values of k between 8 and q, the prefix lower bound applied to H=floor(k/3)q² therefore gives ∑_a S_k(X_a)≳q^(2/3)k^(1/3). If r=0 this directly contradicts the line bound. Otherwise Hölder gives

    ∑_a (S_k(X_a)/k^(1/3))^(3/2) ≳ q/sqrt(r).

Summing in k and applying the endpoint Hardy bound to each chart yields q log q / sqrt(r)≪ M r q. Equivalently r≳(log q)^(2/3) under the assumed polylogarithmic line budget. With constants chosen appropriately this proves the lower bound on r+ℓ. It applies also if sqrt((r+1)B_q)=o(q^(2/3)) along the tested sequence. For bounded r,ℓ the more flexible B_q=o(q²) and bounded moments already rule out cubic price by taking the smaller-scale cutoff from the endpoint argument.

Unrelated charts need not satisfy the mixed condition, as witnessed by the two exact complementary pentagons in FiniteUnionChartRamsey.md. Those require the separate Ramsey argument. No deduction here forces the arbitrary original row to be covered by a given finite family.
