# A complete cofactor theorem over the field of three elements

Let the fixed word, morphism σ and integer Hankel determinant H(n,k) have the meanings in the W44 source comparison. Write N=2^m and U=σ^m(2), and let P_m(X)=Σ_{j=0}^{N−1} U_j X^j, using the literal integer values of the four letters.

**Theorem.** In F₃[X], gcd(P_m(X),X^N−1)=X−1 for every m≥3. For m=0,1,2 the gcd is 1. Consequently, if w_s=w_{s+1}=2, then for every m≥3 and δ=0,1,2,3,

    H(2^m−1, 2^m s+δ) ≠ 0 (mod 3).

The occurrence at s=1 gives four explicit infinite families. The theorem is uniform in every actual doubled-2 occurrence. It gives an exact order/shift family in the original integer problem and does not decide arbitrary orders or shifts.

## Root-of-unity calculation

Let f=(1,2,3,4)ᵀ. The two pullback matrices L,R have (Lg)_i=g_left(i), (Rg)_i=g_right(i) with left=(1,2,1,3), right=(2,3,4,2). Set S=L+R. Write c_{d,j}=(σ^d(i)_j)_{i=1}^4. The depth-two matrix with these columns has rows 1223,2314,1232,1423 and determinant 10, a unit mod 3. At every depth d≥2 the columns span F₃⁴: at the next depth the span is im L+im R, and these are distinct hyperplanes given by equality of coordinates 1 and 3, or 1 and 4, respectively.

All roots of X^N−1 are simple. For one of exact order 2^ℓ with 1≤ℓ≤m, fold P_m modulo X^(2^ℓ)−1 using v=e₂ᵀ S^(m−ℓ), the occurrence counts of the depth-ℓ subblocks of U. Successive v up to a power of 2 are (0,1,0,0), (0,1,1,0), (1,1,1,1), (2,3,2,1); multiplying the last row by S doubles it. At a primitive root ζ of this order, ζ^(2^(ℓ−1))=−1. Subtracting the two half-blocks gives coefficient rows w=v(L−R) applied to c_{ℓ−1,j}.

For ℓ=1 the value wf is nonzero mod 3 for every v; for ℓ=2 at least one of wLf,wRf is nonzero. The minimal polynomial of a primitive fourth root is X²+1 over F₃, so a nonzero remainder of degree at most one suffices.

For ℓ≥3 put u=2^(ℓ−3), z=X^u. The cyclotomic polynomial X^(4u)+1 factors over F₃ as

    (z²+z−1)(z²−z−1).

Each displayed factor is irreducible as a polynomial in X. Indeed every root is a primitive 2^ℓ-th root and has degree ord_(2^ℓ)(3)=2^(ℓ−2)=2u. To see the order, v₂(3²−1)=3, and the identity (y²−1)=(y−1)(y+1) doubles the exponent each time: for y=3^(2^t), t≥1, one has y≡1 mod 8, hence v₂(y+1)=1. Thus v₂(3^(2^t)−1)=t+2 for all t≥1. The order divides the power-of-two group order φ(2^ℓ), so these valuations give its exact value.

Partition the folded polynomial of degree <4u into four blocks of length u, with row codings b₀=wLL, b₁=wLR, b₂=wRL, b₃=wRR. In either factor z²=1+εz, ε=±1, and z³=ε+2z. Its remainder of degree <2u is specified by the two rows

    A=b₀+b₂+ε b₃,          B=b₁+ε b₂+2b₃,

applied to c_{ℓ−3,j}, j=0,...,u−1. For each of the four v and each of the two ε, (Af,Bf) is nonzero (ℓ=3), and at least one of ALf,ARf,BLf,BRf is nonzero (ℓ=4). In particular A,B are not both zero. At larger ℓ the span above ensures some coefficient survives. The eight residue rows are given in receipt.json; mod3_certificate.py constructs each directly from the four substitution rules. The degree bound and irreducibility now show that P_m vanishes at no root of order >1.

At X=1 the total letter sum is 2,5,10 for m=0,1,2 and 18·2^(m−3) thereafter. This proves the gcd assertion.

## From the gcd to integer Hankel minors

Multiplication by P_m on F₃[X]/(X^N−1) has a circulant matrix. Because the modulus is squarefree and the gcd has degree one, its rank is N−1 for m≥3. All row and column sums equal P_m(1)=0. The left and right kernels are therefore both the line spanned by the all-ones vector. At rank N−1 the adjugate is nonzero. Its columns are in the right kernel and its rows in the left kernel, hence it is a nonzero scalar times the all-ones matrix. Every cofactor is nonzero over F₃.

At position Ns the original word contains UU. The entries of a matrix of order N−1 starting at Ns+δ, 0≤δ≤3, all lie in these 2N actual letters. They are U[(δ+i+j) mod N]. On the N-cycle, i ranges over every row except one and j over every column except one, after reversing and cyclically shifting its column labels. Thus up to sign its determinant is a cofactor of the circulant. It is nonzero mod 3, hence a nonzero integer.

## Checks

Run `python3 mod3_certificate.py` to reproduce the residue tables. As separate controls the script expands the literal morphism, calculates polynomial gcds through m=9 by Euclid, and computes the twenty claimed Hankel minors directly by field elimination at m=3,...,7. The universal proof uses only the eight residue-row checks and the spanning and irreducibility arguments. An independent reviewer recomputed the eight residue rows, inspected the endpoints and checked the adjugate argument. The result makes no nonsingularity claim for general matrices of order N−1 away from the stated blocks.
