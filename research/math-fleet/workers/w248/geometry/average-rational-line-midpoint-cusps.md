# Congruent midpoint rows on rational lines put most signed cusps beyond 6.9065 log n

For all but O(N^0.99995) integer moduli n∈[N,2N], the true signed ball of radius floor(6.9065 log n) contains at most O(n^0.99995) points of each of the two translation circles {Tᵏ} and {−Tᵏ}. Each circle contains n points. In particular the original registered signed diameter is at least 6.9065 log n up to integer rounding on a set of density one, also of relative density one among primes. This improves the all-level lower coefficient 6.81658 on most levels. The stronger exception rates below hold simultaneously with their listed circle-hit exponents.

| c | exponent a: at most O(N^a) exceptional levels and O(n^a) hits per circle on each other level |
| --- | --- |
| 6.85 | 0.912 |
| 6.875 | 0.951 |
| 6.90 | 0.990 |
| 6.905 | 0.99761 |
| 6.906 | 0.99917 |
| 6.9065 | 0.99995 |

The gain uses the arithmetic of actual *pairs* of midpoint rows, not just the number of halfwords long enough to have a vector of norm n. All unspecified constants are independent of n,N. Write l=log α, α=((3+√13)/2)^(1/4). In a dyadic interval one may use m=ceil(c log(2N)/2)+2 in every halfword upper bound.

## The primitive displacement direction and a separated line

For a signed integral word W reaching a translation at a modulus n, write W=P Q⁻¹ with |P|,|Q|≤m by cutting its spelling in half. The bottom rows x,y of P,Q are primitive and satisfy x≡y mod n if W≡Tᵏ. To treat −Tᵏ change the sign of one half, costing at most two integral marks. Exact equality x=y gives a genuine integral translation, hence at most O(m) reached exponents per modulus. For a nontrivial match choose the larger row to be x, with X≤||x||₂<2X, and Y≤||y||₂<2Y in dyadic bins. Then X≫N, because ||x−y||≥n. The entry bound gives X,Y≤N^O(1).

There is a primitive integer direction z and a nonzero scalar q with x−y=qz, n|q, ||z||≪X/N. For fixed x there are O((X/N)²) choices of z, counting signs harmlessly. Put t=det(x,z)=det(y,z). The case t=0 cannot arise for primitive different x,y: collinearity would give y=−x and n|2x with n>2. The continued-fraction partial quotients of the normalized rational direction of x are ≤m+O(1), since it is a row of a word of length ≤m. Indeed transposition costs at most two projective marks (S W⁻¹ S⁻¹=Wᵀ), and its columns in a positive upper/lower shear word are ordinary convergents, with at most a terminal-1 merge or a leading swap. See 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7.

For ||z||≪X/N the standard best-approximation bound before the rational endpoint gives

    |t| ≫ X/((m+1)||z||) ≫ N/(m+1).

For detail, by signed coordinate changes write x=(B,A), 0≤A≤B≈X, and z=(q₀,p₀). If q₀=0 the determinant magnitude is ≥B. Otherwise 0<|q₀|<B for large N. Choosing consecutive convergent denominators bracketing |q₀| gives |q₀ A/B−p₀|≥1/((m+O(1))|q₀|), as in the cited norm proof. Since also |t|≤||y|| ||z||, a necessary size bound on the second row is

    Y ≫ N²/((m+1)X).

Once x and z are fixed, every candidate y is on the single lattice line det(y,z)=t. Any two distinct integral points y₁,y₂ on this line differ by b z for an integer b. Hence |det(y₁,y₂)|=|bt|. In one signed-permuted coordinate octant, any two directions in an angular interval of width O(N/Y²) have determinant O(N) when the vectors have norm <2Y. Therefore **at most O(m+1) distinct line points** from this bin can occur in such an interval; the difference of their integer line parameters is O(N/|t|).

## Covering short-word directions without paying for the whole word

Cover the possible y directions by ordinary continued-fraction prefix intervals crossing denominator Y/√N. In this proof Y/√N grows by a fixed power of N: the integral matrix height bound X≪α^m and c≤6.9065 give X<N^1.04, so the preceding size bound gives Y>N^0.95 eventually. Up to finitely many octants, the endpoint direction of y is given by a string of positive run matrices Cₖ=[[k,1],[1,0]], total cost Σ(k+1)≤m+O(1). This is the positive integral normal form applied to the transposed halfword. When its chosen column is the penultimate convergent, discard the final unused run. The positive core length differs from summed run cost by at most a fixed endpoint adjustment.

At the first crossing, the denominator and hence the prefix norm lie between a constant times Y/√N and O((m+1)Y/√N). This follows from the continuant recursion and digit bound; the final denominator is comparable to Y after the octant reduction. All completions of this prefix have angular range O(N/Y²) by the determinant-one continued-fraction interval formula. Its remaining run suffix has operator norm ≫√N/(m+1), since the full continuant norm is ≫Y and the prefix norm has the given upper bound. Its summed marked cost is at least (log N)/(2l)−O(log(m+1)) by the uniform bound ||Cₖ||≤α^(k+1). Thus the prefix has marked cost at most

    m − (log N)/(2l) + O(log(m+1)).

Each prefix represents a positive integral determinant-one matrix, after a possible final orthogonal swap J, and one of finitely many endpoint orientations. The positive matrix determines its run string (an endpoint rational ambiguity has multiplicity at most two). Consequently the exact integral norm moment of degree η bounds the total available prefix intervals in this bin by

    N^o(1) ρ_η^(m−(log N)/(2l)) (Y/√N)^(−η).

The previous line estimate replaces an entire prefix interval by O(m+1) possible y. This restriction on partner rows is what the fixed-halfword rarity bound alone does not impose.

## Summing the actual incidences over moduli

The number of choices of x in its bin is at most O(ρ_θ^m X^(−θ)) by the independent full halfword moment, since the matrix norm is at least its row norm. A fixed primitive row occurs for at most 2m+1 distinct integral halfword matrices: two such completions differ by a left Tʳ, whose integral length is |r|. Thus after choosing x,y the possible lifts P,Q add only polynomial factors in m. The scalar q in x−y=q z is nonzero of size N^O(1), so the number of eligible moduli dividing it is N^o(1) by the elementary divisor bound. These observations count physical finite hits from above, regardless of duplicated lifts or spellings.

Across n∈[N,2N], multiply the x bound, O((X/N)²) directions, and the partner-prefix bound, with Y≳N²/((m+1)X). Sum over O((log N)²) scale bins. For θ>η+2 the remaining X factor is X^(−θ+2+η), dominated at X≈N. Apart from O(Nm) pure translations, the total is therefore

    N^o(1) (ρ_θρ_η)^m N^(−θ−η/2−(log ρ_η)/(2l)).

For θ=13 and η=6 the exponent of N is

    E(c)=(c/2)log ρ₁₃ + (c/2−1/(2l))log ρ₆ −16.

The exact rational supersolutions in borel-census/average-line-cusp-pressure.json certify log ρ₁₃<4.12042146, log ρ₆<2.11942259. A separate rational Taylor lower bound for exp(4·0.29869081) proves l<0.29869081 by the positive root of X²−3X−1. The lower coefficient of log ρ₆ in the expression is positive throughout the table. The independent program verify-average-line-cusp-pressure.mjs checks E(c)<2a in every row. For instance at 6.9 the computed rational upper is below 1.979609, and at 6.9065 below 1.999888. The strict margins absorb N^o(1). Markov counting gives at most O(N^a) moduli with more than N^a hits, as claimed for both signs together.

## Individual original spheres and nearby translation cosets

On the good levels the entire exterior at floor(c log n) has ≫n points, and therefore the actual individual signed sphere there has ≫n points by the signed boundary estimate and the injective inner ball. More generally fix c<c′ in the final range, with c′ a table value. Set r=floor((c′−c)log n)−2. For any k outside the radius-c′ translation circle hit set and any |A|≤r, the point A Tᵏ lies outside B(floor(c log n)), by the triangle inequality. Distinct primitive first columns of such A give disjoint right-translation cosets. For r below a sufficiently small multiple of log n, all these integral columns have norm <n/2, so their distinct integral values remain distinct modulo n. There are ≫φʳ/(r+1) of them: the integral ball has ≍φʳ points and any first-column fibre contains O(r+1) integral matrices. Thus the actual exterior, and the individual sphere when the inner ball dominates this exponent, have size at least n^(1+(c′−c)log φ−o(1)) on the same good levels. For example c=6.9 and c′=6.9065 give exponent >1.0031 before the vanishing loss. The preceding proof gives no ordering of consecutive middle layers.
