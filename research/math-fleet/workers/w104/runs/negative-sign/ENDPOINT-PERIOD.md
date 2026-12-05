# Endpoint correction for the exact negative-power spectrum

Use the non-Mersenne notation of ALL-NEGATIVE-POWERS-EXACT.md. For every sufficiently large m the differential uniformity is exactly

* 2a−4 in the negative-sign case B_m=2a−4;
* 2a+2 in the remaining cases if R_a(X)=X^a+(X+1)^a+X^a(X+1)^a is squarefree and its splitting degree divides m;
* 2a otherwise.

Thus the upper bound from the generic odd Frobenius coset is already the true answer over the odd fields where that coset occurs. For each a its possible endpoint enhancement in the full-splitting case is described by one integer: the least common multiple of the irreducible factor degrees of R_a. If R_a is not squarefree, there is no enhancement.

For the first assertion m is odd and geometric folded monodromy is alternating. In any finite ramified fibre there are at most a−2 distinct tags altogether. In any finite unramified rational fibre arithmetic Frobenius has odd sign and hence at most a−2 rational tags. In particular y=1 has at most a−2 rational tags.

If 3 does not divide a then both nontrivial cube roots of unity ω,ω² give output one over the algebraic closure: raising these two roots to power −a permutes the pair, whose sum is one. They have the same F₂-rational tag 1/(ω²+ω)=1. Neither input belongs to GF(2^m) when m is odd. Hence at most a−3 of the rational tags give two inputs; adding both endpoints leaves at most 2a−4.

If 3 divides a, the fractional-linear transformations x↦x+1 and x↦1/x preserve the nonendpoint y=1 equation: multiplicativity sends the output relation to the corresponding reciprocal relation. They generate PGL₂(F₂) of order six. Its nonidentity involutions fix only a member of {0,1,∞}, and its elements of order three fix the nontrivial cube roots, absent in odd m. Thus the group acts freely on the nonendpoint solutions, and the complete endpoint fibre is 2 modulo six. Its only possible even size strictly between 2a−4 and the bound 2(a−2)+2 inclusive is 2a−2, which is 4 modulo six. This rules it out.

For the full-splitting case the bound B_m=2a already attained generically can only be improved by 2, requiring all 2a roots of R_a to be distinct and rational. Its degree is exactly 2a; neither endpoint is a root. A squarefree polynomial over F₂ splits over GF(2^m) exactly when all its irreducible factor degrees divide m.

There is a second squarefreeness test. Put c equal to the odd part of (a+1)/2. The only critical labels at finite nonzero outputs are λ∈μ_c other than one, whose values are (1+λ)^(a+1). Thus the y=1 polynomial is squarefree exactly when μ_c contains no pair of elements adding to one, equivalently gcd(X^c+1,(X+1)^c+1)=1. The endpoint script independently verifies this criterion when it computes the squarefree decomposition. When a>1 and 3 divides c, the two nontrivial cube roots already obstruct squarefreeness.

`endpoints.py 129` computes the attached 64 exact records using binary polynomial gcds and distinct-degree factorization. The file also evaluates Mersenne exponents as an independent endpoint calculation (their full generic maxima belong to the separately proved Mersenne analysis). For example a=9 has endpoint splitting degree 9; a=19 has splitting degree 30 and negative sign in odd m, so its eventual sizes are 34 in odd m, 40 at multiples of 30, and 38 in the other even degrees.
