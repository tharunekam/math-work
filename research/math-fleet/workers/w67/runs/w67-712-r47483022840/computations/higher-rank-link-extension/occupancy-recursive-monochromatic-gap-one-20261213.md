# Recursive monochromatic completion and exact gap-one fibre count

This is a lower-strand refinement of the distinct-fibre shared-clock construction, not an exact unrestricted Turan-density solution. The completion is the usual iterated blow-up idea; the contribution here is its application to these exact shared-clock certificates and the integer optimizer for the completed gap-one estimator.

## All ranks and gaps

Let q>=k>r>=3 and let a template of retained distinct r-label subsets contain no complete k-label set. Its equal-fibre density is F=r! times the number of retained subsets divided by q^r. Repeat the same template on each fibre, to arbitrary depth: an r-set is retained if at the first coordinate where its labels are not all equal, they are all distinct and form a retained template child. Nonmonochromatic repeated-label children are always missing. At the bottom all still-monochromatic children may be declared missing.

For any k-parent, consider the first coordinate splitting its vertices. If all k labels are distinct, the template supplies a missing child. Otherwise the parent contains a repeated label and a different label; because r>=3, take two vertices with the repeated label, one with a different label, and extend arbitrarily to r vertices of the parent. This child is nonmonochromatic and repeated at the first splitting coordinate, hence missing. If the parent never splits, bottom-level missing children suffice. Thus every finite depth is valid. Taking balanced blow-ups and then depth to infinity gives density F times the geometric sum with ratio q^(1-r), i.e. F/(1-q^(1-r)). For arbitrary fixed weights, the same argument uses ratio sum_i w_i^r. If F is a clock expectation, there is a deterministic template attaining at least that expectation. The argument applies to all prior distinct-only clock certificates, including the omitted-triple exact values. It does not apply without checking mixed-parent coverage to arbitrary full-partition constructions.

## Exact equal-fibre gap-one optimum

Use the preceding exact formula F_r(q)=(q)_r/q^r product_{j=1}^{q-r} r*j/(r*j+1). Write G_r(q)=F_r(q)/(1-q^(1-r)). Then

    G_r(q+1)/G_r(q) = r*q*(q^(r-1)-1) / ((r*(q-r+1)+1)*((q+1)^(r-1)-1)).

The difference of numerator and denominator equals the old ratio numerator-minus-denominator minus the constant C=r(r-1)-1. At r=3 this difference factors as q*(7-q), so the maximum is attained exactly at q=7 and q=8, with G=243/728.

For r>=4 set N=r^2(r-1)/2, a=(r-2)/3, B=floor((r+1)/3), q*=N-B. The preceding gap-one proof establishes the old ratio strictly below one for q>=q*, so the new ratio is also strictly below one there. For r+1<=q<q*, put x=q+1. The previous cubic Taylor lower bound shows the old numerator-minus-denominator is at least x^(r-3)*((N-x)*x-N*a). The bracket is a concave quadratic on [r+2,N-B]; hence bounded below by its smaller endpoint value.

At x=r+2, N>=4(r+2) and a<=(r+2)/3, so the bracket is at least (5/12)N(r+2). At x=N-B, B-a>=1/3 and B<=r/2, so the bracket is at least (N-B(r-1))/3 >= r(r-1)^2/6. Both endpoint bounds, multiplied by (r+2)^(r-3)>=r+2, strictly exceed C for r>=4. Therefore all new ratios before q* strictly exceed one. This proves q* uniquely maximizes G among integer q>=r+1 for r>=4. Unlike the uncompleted construction, the weighted recursive optimizer is not proved.

The exact BigInt regression verifies adjacent signs for ranks 3..100, both Taylor endpoints for 4..100, and every ratio through q*+10 for ranks 3..12. It also computes 10 exact-product directed bounds and amplifies 24 pinned omitted-triple fractions. No assertion of an overall catalogue improvement or unrestricted exact density. No kernel credit for this new theorem yet.
