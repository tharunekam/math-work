# Arbitrarily many independent gap lengths in sharp original cusp levels

Let B=[[10,3],[3,1]], T=[[1,1],[0,1]], λ=(11+3√13)/2, α=λ^(1/8). Fix an integer m≥1 and a real power interval 0<β₁<β₂<1. There is an explicit open set of normalized positive gap lengths for the following construction. For arbitrary integer tuples in that set, put

    j=a₀+⋯+aₘ,
    A=B^(a₀)T B^(a₁) T⋯T B^(aₘ),     Ae₁=(x,n),
    k=x² mod n in {0,…,n−1}.

For every sufficiently large j the construction yields Θ(j^m) **distinct physical integer moduli** n, in a relative interval of width O(λ^(−δj)) about Cₘ λʲ for some fixed δ>0. Different j give disjoint blocks. All these signed Cayley graphs have a translation with n^β₁<k<n^β₂, distance 16j+O_m(1) for each central sign, and a marked word of length ≤16j+2m+1. The constants may depend on the fixed gap box and m. In total there are Θ(J^(m+1)) distinct levels with J≤j≤2J.

For every η>0, apart from Oη,m(J^η) values of the *single total length* j in that interval, every modulus in the corresponding block simultaneously preserves the exact signed distances |t| and |t|+2 to ±Tᵗ for all |t|≤16j+cη,m√log j. Consequently Pₙ−2Hₙ≡−(1+z)² through that whole range, and all signed-to-projective consecutive comparisons between ranks 3 and the cutoff agree. At most Oη,m(J^(m+η)) of the Θ(J^(m+1)) physical levels can be excluded. Each far k is already reached at 16j+O_m(1).

## The level and its large translation exponent

Choose p₀ with 1/2<p₀<1 and β₁<2(1−p₀)<β₂. Choose the other pᵢ>0, summing to 1−p₀, so that all subset sums of (p₀,…,pₘ) are distinct. Such tuples exist; for example distribute the small remainder in distinct binary proportions. Sums containing p₀ cannot meet those omitting it. Take a sufficiently small fixed neighborhood in the normalized m-dimensional simplex. All individual gaps are bounded below by δj and the intervals of possible subset sums remain mutually separated by δj, after decreasing δ>0 if needed. The number of integral tuples at a fixed total j is Θ(j^m) by elementary box counting in the first m free coordinates.

Let w₊,w₋ be real orthonormal expanding and contracting eigenvectors of B with nonzero coordinates. Expanding the product gives

    n=Σ_S b_S λ^(j−2Σ_(i∈S)aᵢ).

Each b_S is fixed and nonzero. Its factors are the two endpoint eigenvector coordinates and the transition scalars wᵣᵀ T wₛ. For unequal signs the latter equals (wᵣ)₁(wₛ)₂≠0 by orthogonality; for equal signs it is 1+(wᵣ)₁(wᵣ)₂≥1/2. All coefficients belong to the fixed quadratic field by using the eigenprojectors over ℚ(λ). The leading coefficient b_empty=Cₘ is positive; all exponents except ±j have absolute value ≤(1−δ)j. Hence the true integer levels lie in the claimed narrowing blocks.

To prove separation at one j, order the labeled subsets by their fixed separated exponent intervals, and compare two parameter tuples. If they differ, at least one singleton exponent differs. For the first differing labeled exponent, the integer exponents differ by at least one, so the contribution difference has size at least |b_S|(1−λ⁻¹)λ raised to the larger of the two exponents. All subsequent labeled intervals are lower by ≥δj, and their total contribution is negligible. The moduli cannot coincide. The leading exponential separates distinct total lengths for large j.

The indefinite form q(s,t)=s²−3st−t² is invariant under B. Also q(T(s,t))=q(s,t)+2t(s−t). Starting at e₁ all these positive columns have s≥t and q≥1. Before applying the first T from the left, the vector y=B^(a₁)T⋯T B^(aₘ)e₁ has both coordinates and their difference comparable to λ^(j−a₀). Indeed normalized large powers of B converge to the strictly positive expanding eigenprojector with eigenvector coordinates unequal, and the finite positive transition coefficients are bounded away from zero. Thus

    q(x,n)=q(Ty) ≍ λ^(2(j−a₀)),       x²≡q(x,n) mod n.

The chosen proportions imply n^β₁<q(x,n)<n^β₂<n/2 for large j, so this is k itself. The signed integral word A T A⁻¹ reduces to T^k by its primitive first column and has length ≤2(8j+m)+1. Its projective shortest representative at these moduli necessarily has a rotation, since a pure spelling would cost at least k. Choosing signed rotation lifts therefore gives the same bound for both signs. Every such shortest lift is nontriangular, so n²≤20α^(d+1)+2 from 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7 gives d≥16j−O(1).

## Why the small-ray protection is uniform over a whole block

Repeat the sparse-entry fold for a prospective nontriangular W≡Tᵗ of length ≤|t|+1 with 16j−O(1)≤|t|≤16j+h. The modulus is now Cₘλʲ plus its conjugate λ^(−j) term and finitely many terms with exponents sᵢ of absolute value ≤(1−δ)j, all with fixed algebraic coefficients. After clearing denominators, solve the displayed formula for the leading λʲ and use its conjugate to solve for λ^(−j). When replacing a remainder exponent e>j the new ones are e−2j and e−j+sᵢ. Their magnitudes are ≤max(j,|e|−δj); for e<−j use the conjugate version. The originals have |e|≤2j+O(h)<3j. Thus at most ceil(2/δ)+2 rounds bring every remainder exponent into [−j,j]. Only a fixed number of new forms per original form occurs, with constants depending on m and the box. Clearing fixed rational quadratic denominators and keeping the residual congruence modulo the clearing constant works just as in 8e7e8e68f99ecb7c85ea238c5487d77991194f02.

The variable level parameters a₀,…,aₘ add at most m dimensions to the O(h+1)-dimensional hyperplane argument at ec469ada6199165d6902744c87956fc919b5609f. The number of terms, coefficient heights, templates and lattice h-values remains exp(O_m(h+1)); the bounded number of possible child exponents and fold comparisons changes only constants. Thus across *all* tuples at *all* J≤j≤2J the number of possible small t remains at most exp(O_m((h+1)²+(h+1)log log J)). Each |t| determines the single j up to O(h+1), independently of the other parameters. Taking h=cη,m√log J proves the simultaneous exceptional-total-length and signed polynomial assertions as before.

## A closed two-parameter instance

With m=1 take j/5≤b≤2j/5 and A=B^(j−b)T Bᵇ. Write aᵣ=(Bʳ)₁₁, cᵣ=(Bʳ)₂₁=(λʳ−λ^(−r))/√13, Lᵣ=tr Bʳ. Direct multiplication gives

    n=cⱼ+c_(j−b)c_b=cⱼ+(Lⱼ−L_(j−2b))/13,
    k=1+2c_b(a_b−c_b).

The levels strictly increase with b in this entire range. The explicit word has length ≤16j+3, and the exponent grows as n^(2b/j+o(1)) uniformly, from near the 0.4 power through the 0.8 power. The accompanying verify-many-gap-cusp-levels.mjs directly checks determinants, congruences, strict separation of every distinct level, and both closed formulae at 9,088 choices through j=300, using arbitrary precision integers.
