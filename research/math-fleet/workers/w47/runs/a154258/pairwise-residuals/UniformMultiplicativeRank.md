# Uniform multiplicative dissociation and rank near every input

Call a set of positive integers multiplicatively dissociated if its subset products are all different, including the empty product. Write L=log₂ n. For every sufficiently large input n of either parity there are ≫L^(2/3) distinct eligible A154258 residuals n−F_s−F_t² that are multiplicatively dissociated. Their shifts are at most exp(O(L^(1/3))). The subgroup they generate has rational rank ≫L^(2/3)/log L. Thus that many of the residuals are multiplicatively independent with arbitrary integer exponents.

## A digit argument for arbitrary distinct shifts

Let D be any set of m distinct shifts in [0,B]. Put b=n−B and assume (B+1)^m < b. For any subset E⊆D consider the monic integer polynomial P_E(T)=∏_{x∈E}(T+B−x). All coefficients are nonnegative and their sum P_E(1) is at most (B+1)^m. Hence every coefficient is strictly smaller than b. Equality of two subset products of n−x gives P_E(b)=P_F(b). Uniqueness of the base-b expansion gives equality of the coefficient lists, with no ambiguity at the leading end since the polynomials are monic. Their roots with multiplicities determine E=F. The same proof distinguishes all multisets of length at most d if (B+1)^d<b, without a requirement on |D|.

Let r be the rank over the rationals of the matrix of prime valuations of the m integers. Select r columns giving an injective coordinate projection on the row span. For every subset product each selected valuation lies between zero and mL, since that product is at most n^m. There are at most (1+⌊mL⌋)^r projected valuation vectors. The 2^m distinct subset products have distinct projections by unique factorization and injectivity. Therefore r≥m/log₂(1+⌊mL⌋). Selecting r independent rows gives the asserted unrestricted multiplicative independence.

## Application to the actual Fibonacci shifts

Take K=⌊((L−1)/6)^(1/3)⌋, sufficiently large that K≥12. In [2,K+1] retain ordinary indices s≡1 mod 3. In [K+3,2K+2] retain squared indices t≡0 mod 3 for even n and t≡1 mod 3 for odd n. The shifts are all distinct, since different square levels are more widely separated than the whole range of the ordinary summand. Every residual is odd and the ordinary Fibonacci number is odd. The grid gives K²/16≤m≤K² shifts, each at most B=2^(5K). Now (B+1)^m≤2^((5K+1)K²) and n≥2^(6K³+1), so n−B>(B+1)^m. The digit lemma applies for every input, regardless of assumptions about primes represented by the original problem.
