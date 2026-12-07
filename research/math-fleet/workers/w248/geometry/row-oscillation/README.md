# Uniform signed word-ball quantiles on every primitive row and every primitive frame

Write G_n=SL₂(ℤ/n) with the four original signed letters S,S⁻¹,T,T⁻¹. Let B_r be its word ball, let ℬ_r be the integral signed word ball, and let φ=(1+√5)/2 and α=exp(asinh(3/2)/4). Write L=log φ and a=log α. A primitive row modulo n has entries generating the unit ideal. The set F(u,v) of matrices carrying a fixed primitive row u to a fixed primitive row v by right multiplication has exactly n points. Write C(v)=F((0,1),v), the matrices with literal bottom row v.

**Uniform quantile theorem.** For every fixed c below 5.4748371095 and every primitive v, |B_floor(c log n) ∩ C(v)|=O_c(n^(1−ε)) for some ε=ε(c)>0, uniformly in v and n. For every fixed c below 4.0791508487 the same conclusion holds uniformly for every primitive pair u,v with C(v) replaced by F(u,v). In both statements the powers can absorb fixed logarithmic factors. The bounds apply to even, odd, squarefree and nonsquarefree levels.

The literal bottom-row circle is connected by left marked translations. Consequently every signed row, once it first appears, stays represented at each subsequent rank through the 5.47483 log n threshold. For nonnegative weights on arbitrary primitive rows, the sum of weights of rows represented on the actual signed sphere is nondecreasing throughout this prefix. At every sufficiently large n each represented off-plane unit lower-left sheet persists through the same threshold; so does each nonempty odd off-plane translation cell. These last assertions also use the interval theorem in the companion translation-sheets directory. The estimates concern supports and conditional populations; the full adjacent multiplicities g_r are different quantities.

### An elementary bound and its asymmetric improvement

Every integral signed element of length r has operator norm at most α^(r+1), since its projection uses the same marks and the central sign preserves the norm. The projective integral ball has O(φ^r) elements by its free-product normal form. Hence the signed ball does as well. Integral T^k has length |k|. These basic facts also appear in the branch's typical-prefixes and exact-primitive-row-word-metric proofs.

The integer bottom row of a lift of an element in B_r ∩ C(v) has both entries bounded by H=α^(r+1). There are at most (1+2H/n)² possible bottom rows in the requested residue classes. For each fixed integral bottom row, any two determinant-one completions differ by a left T-power. In ℬ_r their exponents differ by at most 2r. Thus

    |B_r ∩ C(v)| ≤ (2r+1)(1+2H/n)².

The asymptotic threshold obtained directly from this inequality is 3/(2a). To improve it, split an integral geodesic word as A B. Choose the prefix length at most s=floor(log_α(n/3))−1 and the suffix length at most r−s when r≥s, using empty suffixes for shorter words. Each suffix fixes the residue v B⁻¹ for the prefix bottom row. That row has at most one integral lift inside the strict coordinate bound n/2. The prefix therefore has at most 2s+1 possibilities for each of O(φ^(r−s)) suffixes. This already gives the stronger cutoff 1/a+1/L=5.4260306….

### Integral traces and the one-dimensional modular family

Every primitive row has a determinant-one completion by Bézout over ℤ/n. The stabilizer of (0,1) consists precisely of the n matrices T^k. Conjugating and translating shows that the complete set F(u,v) is an affine cyclic line in the four matrix entries modulo n. More explicitly, for a suitable invertible P and a fixed solution B₀ it has the form B₀+k(P T P⁻¹−I)B₀, with a consistent choice of P taking the stabilizer to that of u. In particular all differences of three or more integral solutions reduce to multiples of one fixed vector modulo n.

For integral solutions B₁,B₂ of the frame condition, B₁ B₂⁻¹ fixes u modulo n and therefore has trace 2 modulo n. Suppose all solutions have operator norm at most H and 2H²+2<n. The inverse of a determinant-one real matrix has the same operator norm. Hence |tr(B₁ B₂⁻¹)−2|≤2H²+2<n and the integral trace is exactly 2. This excludes both adjacent congruent traces even at even n.

Fix one solution B₀. Each U_i=B_i B₀⁻¹ is unipotent. If there is a nonidentity U_i, choose a determinant-one integral basis with its primitive fixed vector first. In this basis U_i=I+kE₁₂ for k≠0. For any other U_j, the facts tr U_j=tr U_i⁻¹U_j=2 imply (U_j)₂₁=0. Its determinant and trace then imply that it too has both diagonal entries one. All solutions thus belong to a single coset of an integral conjugate of ⟨T⟩. If there is no nonidentity quotient there is at most one solution. For every conjugator P, the integral length of P T^m P⁻¹ is at least |m|: apply the triangle inequality to its jth power, bound below by j|m|−2|P| and let j tend to infinity. Consequently a signed integral radius-r ball contains at most 2r+1 solutions in this trace regime.

### Short frames lie on integral affine conics

Now use the entry bound |B_ij|≤H, and assume 48H³<n². Relative to a fixed solution, each entry vector difference has the form kV+nW over the integers. Every 3×3 coordinate minor of three differences is divisible by n², by determinant multilinearity. Such a minor has absolute value at most 6(2H)³, hence is zero. The affine dimension is at most two, with no condition on the prime factors of n.

The following uniform consequence is useful:

    # {B∈ℬ_r carrying u to v, |B_ij|≤H} ≪ 1+r+(H²/n)^(1/3).

For affine dimension zero the count is at most one. For points on a real affine line, the determinant condition is quadratic in its parameter. At most two points lie on the line unless it consists entirely of determinant-one matrices. In the latter case, right-translate by one integral solution. A direction N satisfies tr N=det N=0 by expanding det(I+tN), so all solutions have common rational fixed direction and belong to one conjugated integral unipotent subgroup, with at most 2r+1 representatives in the original ball.

For affine dimension two, choose a projection onto two matrix entries that is injective on the affine plane. It sends the recorded points into the integer square [−H,H]², and their differences generate a rank-two lattice of covolume at least n. Indeed every two-coordinate minor of differences is divisible by n. The determinant-one condition cuts out a real conic in the plane. The defining polynomial cannot vanish identically: after translating a solution to I, every linear combination of two independent directions would have trace and determinant zero. Conjugate a nonzero direction to a multiple of E₁₂ over ℝ. The vanishing determinant of its sum with the second direction forces the latter's lower-left entry to vanish, and its trace and determinant then force it to be a multiple of E₁₂ as well.

A reducible conic contributes at most two lines, handled above. A single point, an empty real locus or an isolated finite solution causes no difficulty. A nondegenerate conic in the square splits into an absolute bounded number of strictly convex arcs on which both coordinates are monotone. This follows from the elementary ellipse, hyperbola and parabola forms: split at horizontal and vertical tangencies, the edges of the square and at the ends of each real branch. A tangent direction turns strictly in one sense on each arc. Successive edges between recorded points therefore have distinct oriented directions and their total length on a monotone arc is at most 4H. For a planar lattice of covolume δ, the number of distinct directions with representative length ≤Y is O(1+Y²/δ). Indeed two consecutive nonparallel vectors in one quadrant enclose angle at least δ/Y², since their nonzero determinant is a multiple of δ. Bound short edges this way and long edges by 4H/Y, then choose Y=(Hδ)^(1/3). This proves the estimate including thin projected lattices.

Set b=2/(3a) and cut a geodesic at a prefix of length floor(b log n)−C, taking an absolute C large enough to satisfy the strict minor bound. Its entry bound is O(n^(2/3)). For each suffix, the conic estimate gives O(log n+n^(1/9)) prefix choices, uniformly in both primitive rows. The suffix has O(φ^max(0,r−floor(b log n)+C)) choices. At radii around b log n this exponent is nonnegative; smaller radii can also use the ball monotonicity. Thus the uniform arbitrary-frame threshold is b+(1−1/9)/L=4.0791508487….

### The integral 24th moment

The signed integral ball satisfies

    # {A∈ℬ_s : ||A||₂≥n/2} ≪ n^(−24) 1535^s.

Use the positive L,R free-product normal form from typical-prefixes.md. Up to multiplying by endpoint rotations, an element is an alternating sequence of shear runs of lengths k_i≥1. Its marked length differs by at most three from Σ_i(k_i+1), and the initial run type has only two choices. Signs add another factor two. Its norm agrees with that of a product of nonnegative C_k=[[k,1],[1,0]] matrices, since C_k=T^k J and the coordinate swap J interchanges the two positive shears. All endpoint changes here are orthogonal.

For monomials U^(24−j)V^j the substitution (U,V)↦(kU+V,U) has nonnegative coefficients binom(24−j,i) k^(24−j−i) in column i. At x=1/1535 let M be the sum of these substitution matrices weighted by x^(k+1) over k≥1. The accompanying exact-rational program provides a positive integer vector w with Mw<(9999/10000)w in every coordinate. It evaluates Σ k^j x^(k+1) using Eulerian polynomials, with no truncation. Nonnegativity and geometric summation then bound the sum of (1,1)-entry-sums of all run products to the 24th power, weighted by their total cost, since the same monomial substitution iterates under matrix products and every coefficient is nonnegative. More explicitly, applying the weighted substitution repeatedly to (U+V)^24 and then evaluating at U=V=1 sums exactly the required powers of matrix entry sums. The operator norm is at most the sum of entries. The bounded discrepancy in marking costs is an absolute factor, and Markov's inequality now gives the displayed estimate.

### Uniform bottom-row split

Put q=1/L, β=(2a q−1)/3 and p=log(1535). Their approximate values are q=2.0780869212 and β=0.0804703026. Define s₀=(25−β)/p=3.3967501883.

For c<q+s₀, choose s<s₀ and q′<q sufficiently close to s₀ and q that c<s+q′. Among words of length at most c log n cut off an integral prefix A of length at most s log n and a suffix B of length at most q′ log n, using an empty suffix if appropriate. If ||A||₂<n/2 then, for any fixed B, its bottom row modulo n determines the integral bottom row uniquely. Its signed integral completions in this prefix ball have O(log n) possible left translation exponents. The good prefixes and suffixes together therefore contribute O(log n·n^(Lq′)) endpoints.

Otherwise there are O(n^(−24+p s)) possible high-norm prefix matrices. For each A the suffix has a prescribed primitive frame from bottomrow(A) to the desired v modulo n. Its entry bound is H≤α n^(a q′). Since a q<2/3 the strict conic condition holds for sufficiently large n. The direct conic estimate gives O(log n+n^β) possible suffix matrices. This uses the actual available suffix length q′ log n, which is smaller than b log n. The total exceptional count is O((1+log n)n^(−24+p s+β)), with exponent strictly below one. Combining the two contributions proves the stated threshold q+s₀=5.474837109570998….

Each literal row has exactly n points and its signed heights form an interval by connectivity under left T. Thus almost all of each row lies beyond this prefix. For a fixed lower-left entry c and second lower entry d in a primitive bottom row, the n possible upper rows have a varying by c, with m=n/gcd(c,n) possible values, each repeated n/m times. The condition a≠±d omits at most two such values. Whenever any off-plane point remains, at least one third of the entire row is off-plane (check m=1,2 separately). This implies the same power-saving relative proportion in every nonempty off-plane row, hence in every off-plane translation cell by summation. The previously proved cell interval results yield the stated support persistence.

### Finite checks and the limit of this claim

The row census computes all signed distances with the literal four original letters and, for each primitive row, its minimum and maximum. It reports the full histogram of differences. It also records the largest row minimum and the smallest row maximum. These can occur in the reverse order, so even the existence of a common sphere for all literal primitive rows is a different question from the all-modulus common sphere theorem for unit lower-left sheets.

The separate C++ frame control constructs signed integral word balls and evaluates every primitive initial row at its listed (n,radius). It tests the integral trace and line conclusion whenever the conservative Frobenius bound gives 2||B||_F²+2<n, and tests affine planarity whenever the stated volume condition holds. Outside that sufficient regime it also records actual higher-dimensional fibers. It checks two-coordinate divisibility and three-coordinate divisibility in the same direct traversal. The Python moment certificate uses integer and rational arithmetic for every decision.

    python certify-moment.py
    c++ -O3 -std=c++17 primitive-frames-check.cpp -o frame-check && ./frame-check
    c++ -O3 -std=c++17 census.cpp -o row-check && ./row-check 2 240

The 239 complete signed levels 2 through 240 have 694,435,950 matrices on 3,851,831 primitive-row circles. Every circle has positive oscillation in this range. A common rank for all literal rows occurs at just 82 of these levels. At n=199 the least row maximum is 28 but the largest row minimum is 30; the least oscillation among all rows is 3 and among rows with two unit entries it is 6. At n=240 those four numbers are 31, 29, 6 and 8 respectively. Every complete group order and diameter was separately compared to the independently archived original signed sphere tables. This finite observation does not settle positive oscillation of every signed row at arbitrary odd level. The independent primitive-frame test made 186,287,616 marked evaluations over 18 parameter choices.
