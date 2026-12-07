# Long physical tripling chains in finite cubic-span Bose rows

For every integer h≥1 there are arbitrarily large finite ordinary B₃ sets A of n positive integers with

    diameter(A) ≤ [27·3^(3h)/(h+1)^3] n³,
    |{d∈D_A : d/3∉D_A}| ≤ n²/(h+1).

Here D_A uses exactly the finite row A. In fact A is the disjoint union of equal-length ordinary integer chains c,3c,…,3^h c. Thus the order 1/log D of the smallest possible normalized individual dilation deficit at cubic price D is sharp, already for the fixed multiplier 1/3. This assertion concerns individual endpoint rows.

## An invariant finite field chart

Fix Q=3^m with 3∤m and v=Q³−1. The polynomial X³−X−1 has no root in the prime field and is irreducible there. Choose one root θ in the field with 27 elements. In the compositum with the field of Q elements, θ has degree three over the latter field because 3∤m. The compositum is the field with Q³ elements. Choose a multiplicative generator g of that field and put

    C={c mod v : g^c=θ+a for some a∈F_Q}.

There are Q labels. Equality of two triple sums modulo v gives equality of the two monic cubic products ∏(θ+a_i). Their polynomial difference has degree at most two, so it vanishes identically by the degree of θ. Factoring the polynomials yields the same multisets of sites. Thus C is modular B₃, by the Bose–Chowla argument. Moreover (θ+a)³=θ+(1+a³), so multiplication of exponents by 3 permutes C. All unit dilates uC retain both properties. [Nathanson, *The Bose–Chowla argument for Sidon sets*, Journal of Number Theory 238 (2022), 133–146](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf).

## Placing a positive fraction of a fixed short interval

For any fixed subinterval J⊂(0,1) of length ℓ, some unit u modulo v places at least (ℓ−o(1))Q members of uC at physical representatives c with c/v∈J as Q→∞. Indeed a uniformly selected unit sends each element of additive order w to a uniform element of that order. Reduction of the group of units modulo v onto the units modulo w is surjective for w dividing v, by lifting prime power components. The resulting representative divided by v is a uniform reduced fraction j/w with 1≤j≤w. Inclusion-exclusion bounds the number of j in wJ coprime to w by ℓφ(w)+O(2^ω(w)). Here 2^ω(w)/φ(w)→0: the factors are 2/(p^(e−1)(p−1)), so either an unbounded prime, unbounded exponent, or arbitrarily many primes drive the product to zero. The number of group elements of order at most any fixed K is at most ∑_{w≤K}φ(w). Thus all but O_K(1) of the Q chart sites obey the uniform approximation, proving the averaging statement.

Choose J=[1/(2·3^h),1/3^h) and let C₀ be all representatives of uC in this interval after scaling by v. For large Q the cardinality k is at least Q/(3·3^h). For each c∈C₀ take all its ordinary multiples 3^j c, 0≤j≤h. They lie below v and their residues are still in uC. The physical intervals 3^j v J for different j are disjoint, and multiplication by 3^j is injective, so their union A has n=(h+1)k sites. As representatives in [0,v), A inherits B₃ from the modular chart. Its diameter is at most v<Q³, giving the displayed cubic price bound.

Any gap between two noninitial chain sites divides by 3 to an actual old gap, even if the two chains or levels differ. Thus every missing gap touches one of only k starts, giving at most kn=n²/(h+1) missing gaps. Taking h=floor((log D−log 27)/(3log 3)) for sufficiently large D gives the upper order 1/log D with arbitrarily large examples. Conversely the finite inequality in *FiniteAffineGapCycles.md* at H=3 gives an order 1/log D lower bound, for instance by taking j=ceil(log_3(144D)) and then passing n→∞. Both sides are statements about actual n-site rows of diameter at most Dn³.
