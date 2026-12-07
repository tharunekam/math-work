# An explicit finite Laplace-transform obstruction at each individual dense B₃ cutoff

Let A be any finite or infinite ordinary B₃ set of positive integers, X>0 and c>0 with A(X)≥cX^{1/3}. Write F_X(s)=X^{-1/3}Σ_{a∈A} exp(−sa/X). There are explicit numbers M=M(c) and δ=δ(c)>0, independent of the row and horizon, such that for some integer 2≤m≤M+1,

    |F_X(m)/F_X(1) − m^{-1/3}| > δ.

The same integer m witnesses an error exceeding δ^h against m^{-h/3} in the ratio for **ordered h-sum Laplace transforms, simultaneously for every integer h≥1**. The constants below prioritize an explicit positive bound. In contrast to a compactness proof the test applies already at the specified horizon with no additional onset threshold.

Set g=e^{-1}3^{-2/3}/Γ(1/3) and choose

    J = 1+ceil(7168 (e/(cg))^3),      w = 4^{−(J+4)},
    M = ceil((32e/(g w²))²),          δ = g w/(8·3^M).

## Moment comparison on a bounded interval

Put μ=X^{-1/3}Σδ_{a/X} and K=F_X(1)≥c/e. The measure e^{-x}dμ(x)/K is a probability. Push it forward by y=e^{-x} onto [0,1] to obtain ρ. Its kth moment for k=0,1,... is F_X(k+1)/F_X(1). The comparison probability τ is the same pushforward of e^{-x}x^{-2/3}dx/Γ(1/3); its kth moment is (k+1)^{-1/3} by the Gamma integral.

If all the first M moment differences have absolute value ≤δ, any function ψ:[0,1]→[0,1] with Lipschitz constant H obeys

    |∫ψ dρ − ∫ψ dτ| ≤ H/√M + 3^M δ.

Indeed the degree-M Bernstein polynomial is E[ψ(Z/M)] with Z binomial of parameters M,y. Its uniform error is at most H/(2√M) by the variance of Z/M. The sum of absolute monomial coefficients is at most Σ_i binom(M,i)2^{M−i}=3^M by expanding y^i(1−y)^{M−i} and using 0≤ψ≤1. Apply the two approximation errors and the moment estimate.

For an open cell (nw,(n+1)w)⊂[0,1] use a bump in the x variable that equals one on the middle half, is zero outside the cell, and is linear on the two remaining quarter-intervals. As a function of y=e^{-x}, extended by zero, it is 4e/w-Lipschitz. If the cell is contained in [r,3r]⊂[0,1], the τ density in x on the cell is at least g r^{-2/3}. Thus its τ bump integral is ≥g w r^{-2/3}/2. The two moment-error terms together are ≤g w/4 by the displayed choices of M and δ. Since r≤1 and e^{-x}≤1, this forces

    μ((nw,(n+1)w)) ≥ K g w r^{-2/3}/4.

## Integer-signed packing contradicts simultaneous moment accuracy

For j=0,...,J−1 put P=64·4^j and r=Pw. Then r≤1/16. Choose x-cell index i in [P,5P/4) and y-cell index l in [3P/2,7P/4), integers in both cases. Use the z-cell of index i+l−1. All three open cells lie in [r,3r]; z lies strictly above both x and y. Every triple in their product satisfies 0<x+y−z<3w. Their products are disjoint as (j,i,l) vary: the x-scale ranges are disjoint across j, and either the x- or the y-cell changes within one scale.

There are P²/16 choices at each j. By multiplying the three forced cell mass estimates, their contribution per scale is at least

    (P²/16)(K g w r^{-2/3}/4)^3 = K³g³ w /1024.

Consequently the sum over all J scales exceeds 6w. But the product measure of these boxes is X^{-1} times the number of corresponding ordered integer triples. Every triple is proper, and all outputs are positive integers strictly below 3wX. For an ordinary B₃ row each such output has at most two ordered proper representations, by the cancellation argument in TwoScaleOscillationOfTrueSumsets.md. Their total normalized mass is therefore ≤6w, even for very small X. This contradicts simultaneous moment accuracy. The zeroth moment agrees identically, so the discrepant m is at least two.

The normalized ordered h-tuple transform is exactly the hth power of the site ratio. The inequality |u^h−v^h|≥|u−v|^h for u,v≥0 gives the common witness for every h. At fixed h≤3 an unordered sumset transform differs after multiplication by h! only by lower-order repeated-coordinate terms at large dense cutoffs. No effective bound of feasible computational size is claimed for M(c). The obstruction still allows nonhomogeneous scaling profiles with positive cubic lower density.
