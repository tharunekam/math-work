# Exact symmetric integral lifting across a modulus

Fix an integer modulus m≥2. All entries of a lift are integers, including its diagonal. Write Lₘ(A) for the smallest rational rank of a symmetric integer B congruent entrywise to a given symmetric integer A modulo m. Then
$$ L_m(A)=\#\{i:m\nmid d_i\}, $$
where d₁|⋯|dₙ are the nonnegative Smith factors of A, padded by zeros. This is also the optimum if one allows nonsymmetric integral lifts. The proof below is an application of ordinary integral Smith normal form; it requires no classification of bilinear forms at the prime two.

If b of the factors survive, they form an initial segment. Some p^h exactly dividing m fails to divide d_b, and thus fails to divide every d_i for i≤b. The image of A on (ℤ/p^h)ⁿ is the direct sum of b nonzero cyclic p-groups. It needs b generators: its quotient by p times itself is an elementary abelian group of dimension b. If an integer matrix C of rational rank t has the same reduction, its columns generate a free abelian group of rank t. Reducing a basis for this group gives t generators of its modular image. Therefore t≥b. The case b=0 has zero as a lift.

Choose unimodular integer U,V with UAV=diag(d_i). All entries in the last n−b columns of AV are divisible by m. By symmetry the last n−b rows and columns of VᵀAV are divisible by m. Keep the leading b×b block exactly and zero the other blocks, then reconjugate by V⁻ᵀ and V⁻¹. The integer result is symmetric, entrywise congruent and has rational rank at most b. This also gives an explicit integer factorization through b coordinates.

## The sharp binary-rank profile

For integers s≥0 and h≥1, put
$$ W(s,h)=\sum_{j=1}^{\min(s,h)}\binom{s}{j}. $$
The maximum L_{2^h}(A) over symmetric Boolean matrices of binary rank at most s, with arbitrary matrix order, is exactly W(s,h).

*Upper bound.* Write a binary rank-s factorization in row/column labels x,y. For z=|x∩y|, parity(z)=∑_{j=1}^s (−2)^{j−1}binom(z,j) exactly as integers. Terms of grade greater than h vanish modulo 2^h. Each grade-j term factors integrally through the binom(s,j) subsets of size j. The possibly asymmetric integer truncation therefore has rank at most W(s,h) and the required congruence. The equivalence of symmetric and unrestricted lifts proved above gives a symmetric lift of this same width.

*Lower bound.* Take D to be the nonempty subsets of [s] of size at most h. Form P_{XY}=|X∩Y| modulo two as a bit, on D×D. Let Z_{XT} be 1 if T⊆X and 0 otherwise, for X,T∈D. Ordering by increasing size makes Z lower unitriangular. The exact parity expansion gives
$$ P=Z\,\operatorname{diag}((-2)^{|T|-1}:T\in D)\,Z^\top.$$
After ordering and sign corrections these are Smith factors, each nonzero modulo 2^h. Their count is |D|=W(s,h). The binary rank is s as soon as s>0: the factorization by intersection gives ≤s, and the singletons give an identity minor of order s. Thus the example has the smallest possible number W(s,h) of matrix rows for this lower bound.

The powers-of-two Walsh Smith structure is classical (the W16 [dyadic minor proof](https://github.com/tharunekam/math-work/pull/510) also derives it directly for signed Walsh submatrices). The argument above uses the 0/1 parity matrix, the truncated subset family, and the exact modulus requirement. The signed Walsh coefficients and 0/1 parity coefficients differ by a factor of two in every nonconstant grade.

## Ordinary graphs, free diagonals and asymmetric competitors

Define graph precision-h cost as the least rational rank of an integer matrix agreeing with the ordinary 0/1 adjacency **modulo 2^h on every ordered off-diagonal entry**. Its diagonal is unrestricted, and the matrix may be asymmetric. For every graph with binary free-diagonal fitting rank at most s this cost is at most W(s,h): an exact binary fit is itself symmetric because the prescribed off-diagonal entries are symmetric. Choose its 0/1 representatives and lift them by the upper bound.

The worst case for this graph parameter is again exactly W(s,h). Make two vertex copies of every X∈D. On distinct vertices with profile X,Y use parity(|X∩Y|) as the adjacency bit, including the two different vertices with the same profile. The graph has binary free-diagonal fitting rank exactly s, by its explicit binary factorization and the disjoint singleton identity minor. The submatrix with rows from the first copy and columns from the second copy has no free entries anywhere. It is congruent to P for every admissible directed fit, so its rank is at least W(s,h). The symmetric upper bound certifies equality. The graph has 2W(s,h) vertices; the empty s=0 case may alternatively use an edgeless graph.

For any graph admitting a characteristic-two extension-field rank-r fit, the [fixed-part completion bound](symmetric-two-adic-lift.md) further gives the upper bound W(2r−max(ρ,κ),h). For that graph's prime-diagonal block of binary rank s and d exceptional vertices, filling those vertices' incident pairs exactly instead gives W(s,h)+2d. These exact-congruence bounds concern every pair, whereas the earlier interpolation theorem additionally enforces integer 0/1 equality on a large specified fraction of pairs. The exchange between those two guarantees is explicit in their hypotheses.

The Smith and extremal statements are mathematical proofs. They assert no Ramsey limit or catalogue closure.
