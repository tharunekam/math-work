# Upper masses for the two remaining three-mark cases

Let A be the mass of the side with exactly three generic marks in the finite positive support-minimal stationary problem. If its opposite side has five marks, then A<63/16. If the opposite side has six marks, then A<53/12. In both cases THREE_MARK_INCOMING_MASS.md gives A>3. The four-opposite-mark case is excluded in THREE_FOUR_MARKS.md.

Let k=5 or 6 be the number of opposite marks. Identify them with k distinct, nonzero 3-bit predecessor signatures. At each such marked row i let s_i be the weight of the A atom with singleton predecessor column i, setting s_i=0 when it is absent. Write S=Σs_i and z=Z_A∈(0,1/3). The two side moment bounds give Z_opposite≥z/2. Every nonsingleton A atom spends its weight at least twice among the k marked outgoing capacities. Thus

    A ≤ (k+S−Z_opposite)/2 ≤ (k+S)/2−z/4.

Let K=3z/4. If s_i s_j>K, the square on the two singleton owners cannot select either face having both A endpoints. A face with middle weight at least min(s_i,s_j) is required. The pair Hessian yields 8 min(s_i,s_j)≤3E_ij, where E_ij is the total weight of distinguishing A marks, as in ACTIVE_COUNT_CAPACITY.md. In particular at Hamming distance one, E_ij≤1.

## No singleton above one half

Put θ=max(3/8,√(3z/4)). Two cube-neighbouring marked rows cannot both have s_i>θ by the preceding product and Hessian bounds. This high set is independent in the 3-cube and contains at most four rows, because the cube partitions into four edges parallel to one coordinate. Hence S≤2+(k−4)θ. At k=5 use θ≤3/8+z/2, since (3/8+z/2)²−3z/4=(3/8−z/2)². This yields A≤59/16. At k=6 use θ<5/12+z/4, since 144[(5/12+z/4)²−3z/4]=(1−3z)(25−3z)>0. It follows that A<53/12 here as well.

## A singleton of weight h>1/2

The at-most-one-heavy-atom theorem THREE_MARKS_ANY_HALF.md makes every other A weight at most one half. If h is unmarked, all three marked A vertices have weight at most one half. At a row a Hamming distance d from the owner of h, its singleton weight satisfies

    s_j ≤ min(1/2, max(x,3d/16)),   x=3z/(4h).

Indeed hs_j≤K gives the x bound, and otherwise the Hessian gives 8s_j≤3E_ij≤3d/2. Among the other k−1 cube labels there is at most one at distance three. For k=6 at least one is at distance one: every nonzero cube label has at least two other nonzero neighbours and just one of the seven labels is absent. Therefore

    k=5, h unmarked: S ≤ h+1/2+3 max(3/8,x),
    k=6, h unmarked: S ≤ h+1/2+max(3/16,x)+3 max(3/8,x).

If h is marked, all other k−1 row labels contain its coordinate bit, but only four labels do. This prohibits k=6. For k=5 all four such labels occur. In particular one of them differs from its owner only at this bit, and for that singleton the strong product case gives 8s_j≤3h. Bound the remaining three rows by one half to obtain S≤h+3/2+max(3h/8,x).

For each displayed formula, (k+S)/2−z/4 is bounded by separately convex functions of h∈[1/2,1] and z∈[0,1/3]. For fixed z≥0 the function z/h is convex in positive h, and a maximum of convex functions stays convex. At a fixed h all terms in z are affine or maxima of affine functions. Bound first by the two h endpoints and then by the two z endpoints. The resulting four-corner maxima are 61/16 in the five-mark unmarked case, 63/16 in the five-mark marked case, and 53/12 in the six-mark unmarked case. The 63/16 maximum only occurs at z=0 among the corners and the 53/12 maximum only at z=1/3; both are strict on the actual open z interval.

Run `node verify_five_six_mark_caps.mjs` for a complete enumeration of the cube incidence checks and all twelve rational corner bounds. The proof uses the unrestricted stationary reduction and earlier marked-side lemmas. It does not exclude the two surviving intervals.
