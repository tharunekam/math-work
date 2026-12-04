# Full Mordell–Weil and descent certificate for the weighted gap 3367

The positive pairs (2,15), (9,16) and (33,34) all have cube difference 3367. Taking the middle lower root as reference gives weight $v=35208/35929$, $D=v(1-v)$ and weighted curve $E:y^2=x^3+16D^2$. Its minimal model is $w^2+w=u^3+4457342501768818422$, with $x=4c^2u$, $y=8c^3(w+1/2)$ and $c=6/35929$. A fresh PARI/GP call with no supplied points returned rank bounds [6,6] and cyclic torsion of order three. Re-running the eclib saturation returned index bound 2077 and actual index one for the six points in highrank/seed_3367_six_sat.in.

## Unconditional upper rank

The rank upper bound has a small independent certificate. Put $d=4222483867=7·19·31·61·103·163$. The equality $D=c^3d$ identifies E with the rational 3-isogenous companion of the cube-sum curve $X^3+Y^3=d$. Apply the explicit 3-isogeny rank bound of Elkies and Rogers, §3. The six prime columns have exponent one. All six primes are 1 modulo 3, and $d=1$ modulo 9 gives a seventh row. For each prime q use the cubic character $a^{(q-1)/3}$ in its residue field, identifying its two nonidentity values with 1 and 2 modulo 3 in either order. Use a diagonal entry that makes the row sum zero. At 9 use the character sending 2 to 1 modulo 3. The matrix is

    0 1 2 1 1 1
    0 1 0 2 0 0
    1 1 2 0 2 0
    1 2 2 2 2 0
    2 1 0 0 2 1
    1 2 0 0 1 2
    1 0 2 1 2 0

Its rank is 3 over the field with three elements. Hence the algebraic rank is at most $7+6-2·3-1=6$. The six proven independent points attain the bound. The companion index-sixteen control has $d=300030001$, prime and 7 modulo 9, so its 1-by-1 zero matrix gives upper rank one. These certificates avoid any class-group assumptions in interpreting a separate PARI two-descent. The computation of both matrices from prime factorization is in fermat_selmer_upper.py and its transcript. [Elkies and Rogers, *Elliptic Curves x³ + y³ = k of High Rank*, §3, p. 5](https://arxiv.org/pdf/math/0403116)

## Saturation and the admissible coset

The independent verifier reconstructs all the points and checks agreement with the homogeneous eclib input. For each prime ℓ through 2077 it constructs independent reductions at good primes p≡2 mod 3 with ℓ dividing p+1. The reduction group has order p+1 because cubing is a bijection in the residue field. Multiplication by (p+1)/ℓ sends every ℓ-divisible combination to the identity. Each logged coefficient row is independently verified by exact projective addition against a shared nonzero ℓ-torsion image. The reduction directions give rank six for ℓ≠3. At ℓ=3 the verifier includes the torsion generator as a seventh column. The three descent valuations at 7, 19 and 31 and four reduction directions have combined rank seven. This also detects dependencies up to torsion. There are 312 primes from 2 through 2069. The finite index bound and these separate reductions prove the six given free generators primitive modulo torsion. The six generators therefore give a full free basis.

Let T=(0,4D), and let P,L,M,A,B,C have the labels in highrank/seed_3367_fullpoints.txt. Away from a flex the descent class α is represented by y+4D. At −T use the inverse of the class of 8D, and at the identity use the trivial class. The multiplicativity follows from the chord law on the nonspecial affine locus. Substituting $y=mx+h$ into the cubic gives three x-roots, and the product of the corresponding y+4D values is $(h+4D)^3$. A vertical line pairs inverse classes since $(4D+y)(4D-y)=-x^3$. Equivalently the defining function has divisor three times the difference of the flex −T and the origin. The flex value follows by the local parameter there or by negation from T.

In the prime order (7,19,31,61,103,163), the classes of P,L,M,A,B,C,T are respectively (1,0,0,0,1,2), 0, 0, (0,2,0,2,2,0), (2,1,0,1,0,1), (0,1,0,1,1,0) and (1,1,1,1,1,1). No other primes occur. The dependence conditions therefore force the torsion coefficient to vanish in this basis. Exactly 81 of 2187 coefficient classes modulo three survive. The kernel has index 9 in the free part. Its six independent generators L, M, P+A+B, A+C, 3P and 3A lie in the kernel and have determinant of absolute value 9, so they generate the whole kernel. The full eligible set is its translate by P.

Indeed $b=(y+4D)/(8D)$, so b/v is a cube exactly when the point and pivot have equal descent class. Also $b(1-b)/(v(1-v))=(-x/(4D))^3$, whence both nonzero weighted-coordinate ratios are cubes. The exceptional flexes have a zero coordinate or the b-value at infinity and cannot yield a new positive column. The original weighted points recover ratios (2/9,33/9) and (15/16,34/16) and have difference ratio (9/16)³ relative to the pivot. These positive controls validate the correspondence. The additional ninth-cube condition over all integer coefficients remains open.

The independent implementation is rank_six_verify.py. Its output is rank_six_verify.txt and its modular certificates are rank_six_saturation.tsv. The only numeric-group import is the independent Jacobian implementation in index_sixteen_verify.py.
