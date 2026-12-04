# Quadratic input functions and four exact Pell fibers

On W²−27z²=1, take t=z² and coefficients (a,b,c)=((t−1)/4,t,(9t−1)/4). The two positive integral marks previously proved for every odd positive z on the Pell curve are 3 and 36t−12. This note proves that they account for all eventually positive input functions of total degree at most two in z,W that give square identities on the conic. It also determines all positive inputs through 10¹⁰⁰ on four particular fibers. The original six-input question remains open.

## The mixed quadratic and its larger coordinate ring

First, for x=pt+rzW+q with rational r≠0, put d=W/z and h=d²−27. Then z²=1/h, zW=d/h and x=N/h, N=qh+p+rd. Up to a square denominator the three factors become 4h²+(1−h)N, h²+N, 4h²+(9−h)N. They have no zeros with h, since N(±√27)≠0. Being a square in Q(d,√h) therefore forces their product to be a square in Q(d). Every pair is coprime: the first and third differ by 8N; sharing the middle factor with one of them would require h=−3 or 5, and N=−h², impossible since then d²=24 or 32 and r≠0. The monic middle factor would be a square polynomial. Its cubic coefficient is zero, so the square root would have no linear term, contradicting its own coefficient r at d. This proves the requested specific obstruction.

More generally every coordinate-ring function of total degree at most two on this conic can be written

    x = pz² + rzW + bz + cW + q,     p,r,b,c,q∈Q.

Put u=(W+1)/z, h=u²−27. Then z=2u/h, W=(u²+27)/h. Write x=N/h² with N∈Q[u] of degree at most four. If h² divides N, the function is constant. If precisely h divides N, x has a simple pole at each of the two roots of h, where all three coefficients have double poles. The product has a pole of order nine and cannot be a square. It remains to assume gcd(N,h)=1.

Up to square denominators, write the three factors as

    L1 = 4h⁴+(4u²−h²)N,  L2 = h⁴+4u²N,  L3 = 4h⁴+(36u²−h²)N.

The middle factor is monic of degree eight and coprime to N. Put A=h²+12u² and B=h²−20u². Because 4L2−L1=AN and 4L2−L3=BN, every irreducible factor of L2 with odd multiplicity divides AB. Both quartics are irreducible over Q: at a zero of A we have z²=−1/3, W²=−8, generating a degree-four biquadratic field inside Q(u), and at a zero of B the respective values are 1/5 and 32/5, again generating a degree-four field. The displayed construction recovers u from z,W. The quartics have no common root.

Consequently L2=A^i B^j Y² for i,j∈{0,1} and a monic polynomial Y of degree 4−2(i+j). The coefficient at degree seven in L2 vanishes, as do the odd coefficients in A and B, so the next-to-leading coefficient of Y vanishes when deg Y≥1. Also Y(0)≠0 and Y′(0)=0 since L2′(0)=0. In each of the three possible degrees these constraints make Y even. Thus L2, N and x are even in u. The involution u↦−u changes z to −z and fixes W, so x is a polynomial of degree at most two in W.

If i+j=1 then Y=u²±27 using the constant coefficient. For i+j=2 we have Y=1. Under u↦27/u one has h↦−27h/u², each of A,B gains the factor (27/u²)², and (u²±27)² gains that same factor. Hence L2/h⁴=1+tx is invariant in either case. This involution fixes t and reverses W. It follows that x is affine in t, already classified in the preceding checkpoint.

For i=j=0 the rational function Y/h² is even in u and equals a square root of 1+tx. It belongs to Q(W), and because 1+tx is a polynomial in W, the square root itself belongs to Q[W]. Suppose x has a nonzero linear-W coefficient. If its degree is one then 1+tx has odd degree, impossible. In degree two, the polynomial square root has degree two and takes values ±1 at W=±1. The two signs must differ, since equal values would force a zero linear coefficient in the root and in x. Write the root as ℓ(W²−1)+εW with ℓ≠0 and ε=±1. Then

    x=27[ℓ²(W²−1)+1+2εℓW].

Put F1=1+(W²−28)x/108 and F3=1+(W²−4)x/12. These two polynomials can share a root only at W=±1, where x=4 is necessary; x(+1)+x(−1)=54, so at most one is shared. At the other sign their product is nonzero, ruling out the squareclass W²−1 in the quadratic extension Q(W,z)/Q(W). Thus F1F3 is square in Q(W). The odd-order roots of either quartic must belong to their common root set of size at most one; even degree forces that set of odd-order roots to be empty. Each is a constant times a square. In particular F3 has square leading coefficient 9ℓ²/4, so is a rational polynomial square. After fixing the sign of its leading coefficient to 3ℓ/2, its square root has linear coefficient 3ε/2 by comparing the cubic term. Its values at W=2 and W=−2 would then differ by 6ε, whereas F3 equals 1 at both points. This contradiction finishes the reduction to x affine in t. The exact affine classification in commit d37b7f9f7aa171ffab29c153a34713f32e44124e leaves just x=3 and x=36t−12 among the eventually positive functions.

## Complete finite-input search on four fibers

To enumerate positive x≤T on a fixed z, order the base pair as a=(z²−1)/4, b=(9z²−1)/4, and let c=z² be the remaining coefficient. The coefficients are distinct and b−a=k=2z². If p divides the squarefree part d of 1+cx it must also divide 1+ax or 1+bx, and p does not divide x. Thus d divides the radical of (c−a)(c−b). For each prime p|z, the equation 1+cx=dv² forces d to be a nonzero square modulo p. Keep only the resulting square classes.

The original condition requires (1+ax)(1+bx)=d w². With U=2abx+a+b, V=2w we obtain

    U²−D V²=k²,     D=abd,     U≤2abT+a+b.

If D is square, factor k²=(U−√D V)(U+√D V). Otherwise let g=gcd(U,V), M=(k/g)², and u=U/g, v=V/g. Then gcd(v,M)=1 and u≡jv modulo M for a root j²≡D mod M. Enumerate every divisor g of k and all such roots via prime-power modular square roots and the Chinese remainder theorem. The rational number ((u−jv)/M)/v is reduced. Its difference from (√D−j)/M in absolute value is 1/[v(u+v√D)]<1/(2v²), so it is a continued-fraction convergent. The code enumerates all convergents through the exact denominator cutoff, checks the Pell equality, and finally verifies the required original square by an integer square root. The bound is inclusive.

Four odd powers of 26+5√27 gave exactly the same two input functions and no further positive input through T=10¹⁰⁰. At z=5 the independently archived alternative base pair (6,25) gave the same complete result on (6,25,56), using eight classes and 306 bounded norm records. With the (6,56) base pair there are four classes and 469 norm records. The different counts correspond to different quadratic equations. The control suite compares every positive norm pair against brute arithmetic for D=2,…,43, k=1,…,11, U≤240, including square D and the unit modulus.

Run `python pell_fibers.py 4 100` to produce first-four.jsonl and `python checks.py` for the independent bounded control. The code requires SymPy for prime factorization and modular roots. The open problem is https://mathoverflow.net/questions/511399 .
