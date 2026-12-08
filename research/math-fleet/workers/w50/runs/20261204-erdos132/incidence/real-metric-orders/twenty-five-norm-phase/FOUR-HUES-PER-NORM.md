# Eight to sixteen abundant lengths in the first new grade over F₂₅

In the stable five-adic setting of README.md with a diameter-only deepest grade, write b_h for the number of abundant new lengths reducing to each nonzero norm, k=Σ b_h. Each bank has at most four true hues and the total satisfies **8≤k≤16**. Every tile at this grade has at most twelve double digits. This holds at every cardinality, with no absolute ramification bound.

The lower bound is SEVEN-HUES.md. The upper argument uses the saturated-diameter-star theorem in ../five-roots-sixteen/saturated-stars-common-midpoint.md. In odd residue characteristic two old equal-length diameter pairs with the same midpoint would occupy the same digit. For every doubled digit x and each norm h, the number d_h(x) of other doubled digits in its h-bank is therefore at most b_h−1: exactly b_h other pairs would trigger the saturated-star theorem on the physical diameter endpoints. There are four occupied banks globally. Summing gives t−1≤k−4, hence t≤k−3 in each nonempty doubled set T.

Initially b_h≤5 because the six-regular digit graph with weights at most two gives at most 6n cross edges in this bank, while each hue needs strictly more than n. If k=20 all b_h equal five. A rich tile needs s≥42 sites, hence t≥17 because there are at most 25 digits. The bound just obtained gives exactly 17 doubles. Each vertex of T must attain every degree cap. Then F(x)=Σ_{y∈T}N(x−y) is constant for x∈T. Its leading quadratic part is tN(x) with t nonzero modulo five. Completing the square puts T on one norm circle, of size at most six, a contradiction. So k≤19. Likewise if any tile has t=16, then k=19 and all four degree caps are attained. Again t is nonzero modulo five and that norm circle cannot contain sixteen digits. Consequently t≤15 in every tile, including those without an edge surplus.

For any prescribed bank its digit graph has adjacency matrix A. Direct integer convolution for the unit norm gives

    (A²+3A+I)(A²−2A−4I)=44J,

where J is the all-ones matrix. Multiplication by a residue scalar identifies all four graphs. The replay computes all 25 entries of one column; translation accounts for every column. On the complement of the constant vectors, the four possible real eigenvalues are the roots of the two monic quadratics. Each is less than 13/4: the larger positive root is 1+√5<13/4.

Let w be the occupied-site weights, with t doubles and u singletons, s=2t+u, and E=wᵀAw/2. Since ||w||²=s+2t, subtracting its mean and applying the spectral bound gives

    200E ≤ 11s²+325(s+2t).

If b_h=5 and d,m,l count double-double, double-single and single-single edges, respectively, the star bound and six-regularity give 2d≤4t, 2d+m≤6t, 2l+m≤6u. Thus E=4d+2m+l≤11t+3u. For every integer 0≤t≤15, 0≤u≤25−t, s>0, at least one of these two bounds gives E<5s+1; spectral.mjs checks those inequalities directly. No tile can support five abundant true hues in that bank. We get b_h≤4 and k≤16. Finally if t=13 then k must equal 16 and all four caps are attained; t=13 is nonzero modulo five, so the same norm-circle argument gives a contradiction. Thus t≤12.

This uses the ordinary physical saturated-star result plus the explicit finite arithmetic. It bounds one stage of the five-adic proof and does not complete the unrestricted theorem.
