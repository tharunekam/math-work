# How many physical moduli already have an original extremal-scale collision?

Put A=[[3,1],[1,0]], u=(3+√13)/2, L_j=tr(A^{2j}), α=u^(1/4), and φ=(1+√5)/2. As H→∞ with H=o(j), at least

    exp((log φ−o(1))H)

distinct integers n in [L_j,4L_j) have an actual collision in the original signed radius-(8j+H) ball and in its projective version. This gives a lower bound exponentially large in the added radius, for **each sufficiently large j**. More uniformly the same argument works for H≤δj with any sufficiently small fixed δ>0. In particular for every c>1/log α some positive power of N distinct original levels n≤N already fail exact injectivity at radius ⌊c log n⌋, for every sufficiently large N (with the power depending on c). This complements the subpower upper counts at sublogarithmic slack and the density-one exact original balls.

## Free digit prefixes and exact choice of modulus

Choose m=⌊H⌋≥2. For each composition of m into integers a_i+1≥2, let M=C_{a_1}⋯C_{a_t}, C_a=[[a,1],[1,0]], with determinant e=±1. There are F_{m−1}=exp(m log φ+O(1)) such distinct matrices. Indeed the corresponding product of alternating positive runs L^{a_1}P^{a_2}… is free: the last generator is detected from componentwise comparison of the two columns and can be removed, starting from the identity. The exterior swap J^{t mod 2} is determined by the determinant, so it introduces no identification. Every M has nonnegative integer entries bounded by α^m by the sharp digit norm.

Write T=tr M and U=tr(AM). Let N be the first nonnegative exponent with n=tr(A^N M)≥L_j. It exists with N≤2j: A^{2j} has off-diagonal entry at least its lower diagonal entry, while for a nonempty M its upper-left and two off-diagonal entries are at least one. Thus tr(A^{2j}M)≥tr(A^{2j}). For large j and m≤δj with small fixed δ, both initial traces T,U are less than L_j. The trace recurrence f_{i+2}=3f_{i+1}+f_i shows n<4L_j and N≥2. Also u^N||M||≥tr(A^NM)/2≥L_j/2, so N≥2j−m/4−O(1). Hence there are O(m+1) possible exponents.

The product W=A^N M is an actual positive digit word of cost 4N+m≤8j+H. Its integral trace is this chosen n. Cayley–Hamilton gives W²=nW−det(W)I. The doubled positive run spelling in b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d has length at most 2(4N+m) and contains a rotation, which allows either signed lift at this length. Thus its nontrivial principal sign gives a collision of distinct actual integral signed endpoints in that ball, as does its projective image. No thinness estimate or conjecture is used for existence.

## Recovering two integer linear forms from the single physical modulus

Put F₀^*=0, F₁^*=1, F_{i+2}^*=3F_{i+1}^*+F_i^*. Then A^N=F_N^* A+F_{N−1}^*I for N≥1, and consecutive F_i^* are coprime. If two prefixes at the same N give the same n, then F_N^* divides their T-difference. Now F_N^* is of order u^N, and T≤2α^m. For m≤δj with δ<4, the lower bound on N ensures F_N^*>4α^m for all sufficiently large j. It follows that T is identical, and then so is U. In particular this recovery is uniform throughout the claimed m=o(j) range and for fixed sufficiently small δ.

## Uniform multiplicity from a quadratic norm identity

For M=[[a,b],[c,d]], the two traces determine a+d=T and 3a+b+c=U. With z=b−c, det M=e gives

    (13a−3U−2T)^2−13z²=4(−U²+3UT+T²−13e).

Let D be the integer on the right. Both D and the two coordinates of this norm equation are bounded in absolute value by exp(O(m)). If D=0, irrationality of √13 forces both coordinates to vanish and then determines all four entries. For D≠0 there are exp(o(m)) possible integer solutions uniformly in the admissible T,U,e. Here are elementary details of that divisor bound.

The ring of integers of ℚ(√13) is O=ℤ[(1+√13)/2]. It is norm Euclidean: choose the nearest integers in the two coordinates of a field element in this basis, leaving r+sω with |r|,|s|≤1/2. Its norm is r²+rs−3s², between −13/16 and 13/48 by completing a square in r and in s respectively. Thus division with strictly smaller integer norm is possible, and O is a unique factorization domain. Any solution β=x+y√13, N(β)=D, divides D=ββ′ in O. A rational prime p has at most two irreducible factors counted with multiplicity, since each nonunit factor has absolute norm an integer ≥2 dividing p², hence ≥p. Consequently the number of divisor classes modulo units of D is bounded by ∏_{p^v∥D}(2v+1)^2 ≤ τ(|D|)^4. The elementary divisor estimate τ(q)=O_ε(q^ε) for every ε>0 gives exp(o(m)) uniformly for |D|≤exp(Cm). For completeness one may absorb v+1≤p^{εv} for all sufficiently large p and bound sup_v(v+1)/p^{εv} at each of the finitely many smaller primes.

Within an associate class, the bounds on both real embeddings put |β| between exp(−Cm) and exp(Cm), since |D|≥1. Distinct positive absolute values of units are multiplicatively separated by at least φ: a positive real unit >1 has norm +1 or −1, and its integral trace forces it to be at least (3+√5)/2 or (1+√5)/2 respectively. Thus there are O(1+m) possibilities up to sign. This proves the divisor bound. Each sign choice e provides at most exp(o(m)) matrices with fixed T,U, because x=13a−3U−2T and z=b−c determine a, then d, then b,c.

Combining this with the O(m) possible N shows that each physical n comes from at most exp(o(m)) of the F_{m−1} prefixes. The asserted lower bound follows. To obtain the positive-power corollary, choose m=⌊δj⌋ with δ small enough that 8j+m≤c log L_j and apply the result to the largest j with 4L_j≤N. Since L_{j+1}/L_j tends to the fixed λ=u², j is comparable to log N. For every c>1/log α this yields at least N^{ε_c} distinct physical bad moduli, with ε_c>0.

An exact integer implementation enumerates the prefixes and checks the physical squared matrix at each reported modulus. At (j,m)=(12,12),(20,16),(30,20),(40,24) it returns respectively 45, 266, 1,704 and 11,201 distinct physical moduli. The last run checks all 28,657 digit words. All of these comparisons involve ordinary signed 2×2 integer matrices and the given generators.
