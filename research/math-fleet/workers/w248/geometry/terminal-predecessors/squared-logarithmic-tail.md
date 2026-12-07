# Exact adjacent descent on a superlogarithmic upper tail at every even modulus

There are absolute c>0 and n₀ such that for every even n≥n₀ and every nonempty original signed upper tail of population

    V_j ≤ c (log n / log log n)²,

the registered signed ranks satisfy g_(j+1)≤g_j. The conclusion holds at every later rank as its upper population only decreases. Equivalently, no sequence of strict signed rebounds can have V_j=o((log n/log log n)²). For the penultimate comparison alone the same statement holds if only the last signed sphere has population o((log n/log log n)²), by the signed sector estimate in README.md. This is an exact all-even-level result in a restricted part of the original sphere profile. The previously sufficient filled-rank threshold was of order log n. The theorem gives no conclusion in the rest of the open unimodality problem or at odd n.

Suppose to the contrary that such a sequence has a strict rise at j. The bounded-tail case is already ruled out. Write U=|U_j| for projective upper size and X=L_(j+2), t=|X|. The preceding collar estimates give U comparable to t, V_j=2U+O(1), and |U_(j+3)|=o(t). In particular t→∞. Also j→∞: fixed-radius signed balls have bounded order and cannot leave a bounded or subpolynomial upper population in groups of cubic order.

## Long actual stretches on both sides

Choose integers m with √t≪m≪min(t, log n/log(2t)) and m=o(log n); this is possible by the assumed size bound. In mixed-collars.md the total excess parameter H=O(1+U log(2U)/σ), with σ bounded below by a positive constant times log n. Thus mH=o(t). Except for o(t) sites x there is an e∈{1,−1} for which

    x W_e^i ∈ X  for all |i|≤2m,
    W_e = [[2,e],[e,1]]  in SL₂(ℤ).

Here the matrices specify a positive lift of the projective product t^e s t^(−e) s. Inverting actual signed or projective group elements preserves distance. The same conclusion holds for the left products W_f^i x with one of the two signs f. Powers with distinct |i|≤2m are distinct in the projective reduction when their signed exponents differ. Their real spectral radius is φ² and all nonzero powers of exponent ≤4m have entries bounded by n^{o(1)}, so a congruence to ±I would be an integral equality.

For almost every starting x with a right stretch, at least m/2 of the m sites xW_e^i, 1≤i≤m, also have good left stretches. Indeed for each fixed e and i right multiplication is injective, so there are at most 2m·o(t) bad incidences summed over all starts and i. Choose one common left sign f on at least m/4 of those positions. The resulting matrices W_f^b x W_e^a, 1≤b≤m and a among these positions, all lie in X. Since m²/4>t, two coincide projectively. They differ in both coordinates since short powers are distinct. Consequently, with nonzero k,l of absolute value at most m,

    x W_e^k x⁻¹ = W_f^l   projectively modulo n.

The positive traces of these signed powers are less than n/2. Thus the sign in this conjugacy is positive, and equality of their integer traces forces |k|=|l|. Cayley–Hamilton gives W^k=F_(2k)W−F_(2k−2)I for k>0, and the corresponding expression with W⁻¹ for a negative power. After replacing both sides by inverses if needed, this yields, for almost every x,

    x W_e x⁻¹ = W_f^ν  modulo M_x,
    ν=±1,   M_x=n/gcd(n,F_(2|k|)) ≥ n exp(−O(m)).

Any signed lift of x has the same conjugation action. The divisor in this statement is allowed to vary with x.

## Three distinct marked predecessors, including at composite levels

For an integral matrix A of determinant one write [A]={A,A⁻¹}. In addition to the two W types use E_e=[[3,−e],[e,0]]. There are four different types. They are pairwise noncommuting over the rationals; this follows by multiplying the four displayed matrices. The identities s⁻¹W_e s=W_e⁻¹ and t^e W_e t^(−e)=E_e can likewise be read directly. For a site as above, associate three physical projective neighbors:

| Image | Right type | Left type |
|---|---|---|
| xs | [W_e] | [W_f] |
| xt^(−e) | [E_e] | [W_f] |
| t^f x | [W_e] | [E_f] |

The image conjugates its right type to its left type modulo M_x. Choose one admissible pair e,f for each x. The first map is injective. Within the second map distinct sources with the same e cannot collide, and within the third map the same holds with f fixed. Any remaining collision between entries of this table would impose two type constraints on the same output modulo gcd(M_x,M_y)≥n exp(−O(m)). If the right types coincide and left types differ, the constraints are inconsistent for such a large modulus: unequal members of our fixed finite type list cannot be congruent. Otherwise the right types differ and therefore do not commute. Choose representatives to write the constraints on the four entries of an output Z as two integral linear equations of matrices Z A=B Z and Z C=D Z, with A,C different right types.

For each fixed system the rational solution space has dimension at most one. A nonzero rational intertwiner of A is invertible because its kernel would otherwise be an invariant rational line and X²−3X+1 is irreducible over ℚ. If a common nonzero solution exists, the other solutions differ from it by an element of the common centralizer of A and C. The centralizer of a nonscalar 2×2 matrix over ℚ is spanned by I and that matrix, and A,C do not commute; their common centralizer is therefore just the scalars.

Smith normal form over ℤ now controls solutions modulo an arbitrary large divisor. All nonzero invariant factors are fixed integers. Removing from the modulus the gcd with their product leaves a divisor smaller by at most a fixed constant. On that divisor every solution is zero in the constrained Smith coordinates: explicitly s_i z_i=0 mod M implies z_i=0 mod M/gcd(M,s_i). A rank-four system would force the invertible output matrix to be zero. In rank three every output is consequently proportional to the fixed primitive integer matrix spanning the rational kernel. The proportionality factor and that matrix are both invertible in determinant modulo the remaining divisor. Reversing the one chosen mark in the table shows that a colliding **source** would have to be proportional to one of a fixed finite collection of integral matrices modulo some divisor ≥n exp(−O(m)). This argument does not bound the size of that fiber, and requires no large prime factor of n.

Almost no member of X has this exceptional property. On a good right stretch zW_e^i with |i|≤m, each fixed primitive matrix A can occur projectively in the stated sense at most once. At two such occurrences take the gcd of their two divisors. It is still at least n exp(−O(m)). The two scalar units and the common invertible A cancel, so W_e^(i−i') is scalar modulo this gcd. Its off-diagonal entries have magnitude exp(O(m)) and are nonzero for i≠i'. This contradicts the divisibility for m=o(log n). Thus each right stretch contains at most an absolute number of exceptional sites. For the density statement, every exceptional center x with a good stretch of length 4m supplies m distinct starts xW_e^(−i), 1≤i≤m. The following m powers at each such start remain in X and include x. For any start and either e there are at most the fixed absolute number of exceptional sites just proved. Double counting gives at most O(t/m)+o(t) exceptional centers.

After discarding these sites and those without a torus type, the three images in the table therefore give (3−o(1))t different marked neighbors. At most |U_(j+3)|=o(t) of the distinct images have height j+3. Projective bipartiteness puts all remaining images at j+1. This proves h_(j+1)≥(3−o(1))h_(j+2), and the uniformly bounded difference between g and 2h proves the same lower ratio for the actual signed layers.

## The conflicting original signed sector bound

Let q_i be the coefficients of the signed sphere polynomial divided by 1+X, so g_i=q_i+q_(i−1) and q_i≥0. At the offending rank write a=g_j,b=g_(j+1),c'=g_(j+2). Since q_(j+2)≤V_(j+3)=o(t) (the alternating tail formula, or q_(j+2)≤g_(j+3)), we have q_(j+1)=c'+o(t) and q_j=b−c'+o(t). The established optimal signed sector bound gives q_j≤r q_(j−1), r=F_(j+1)/F_j→φ. Hence a≥(1+1/r)(b−c'+o(t)). The strict rise b>a forces b≤(1+r)c'+o(t)=(φ²+o(1))c'. As φ²<3, this contradicts the three marked predecessor families. There is no sequence of the assumed kind. If no absolute c and n₀ as stated existed, diagonal selection with c=1/k and n≥k would produce precisely such a sequence.

The independent arithmetic executable torus-types.py checks all six pairwise noncommutators and 384 exact rational linear systems with the two right types taken in distinct unordered positions and signed images drawn from all four types. There are 280 rank-four and 104 rank-three systems, yielding 52 primitive projective output lines. The raw list is torus-types.json. The proof uses only their finiteness; the count helps audit the matrix convention.

An independent physical three-channel control constructs every projective intertwining source over each of p=17,19,23,29, lifts it to every determinant-one residue modulo 6, and uses the largest valid local type divisor among p,2p,3p,6p for each source. All four different divisors actually occur at every level. Of 48,960 sources, the 13,824 sources involved in a collision all reduced to the predicted finite exceptional lines. After removing their complete exceptional preimages, the 28,224 remaining sources give exactly 84,672 distinct marked neighbors. The files composite-collisions.py and composite-collisions.json reproduce these checks. These finite samples audit the arithmetic with varying input divisors; the short-stretch argument supplies exceptional sparsity for the actual rising-layer hypothesis.
