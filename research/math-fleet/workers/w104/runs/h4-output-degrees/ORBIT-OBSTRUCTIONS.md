# Frobenius-orbit obstructions beyond the derivative-one fibre

Let q=2^n with n≥1 and let d>0. For the power map on GF(q), denote the normalized derivative by D_d(x)=(x+1)^d+x^d. Define P₀(Y)=0, P₁(Y)=1 and P_{k+2}=P_{k+1}+Y P_k over GF(2). When Y=x²+x, the roots of X²+X+Y are x and x+1. The recurrence gives P_d(Y)=D_d(x). W23 already proved the resulting pairing and trace formula in DicksonPair.lean and PairFiber.lean. In particular, each trace-zero parameter has precisely two preimages under x↦x²+x. For an arbitrary nonzero increment a, substituting x=az scales the normalized output by a^d.

## An exact polynomial criterion

Let T_n(Y)=Σ_{i=0}^{n−1}Y^(2^i). Its roots are exactly the trace-zero parameters in GF(q), all simple. The trace is nonzero because T_n is a nonzero polynomial of degree q/2<q. Thus its kernel has q/2 elements, the degree of T_n. Define the monic resultant R_{n,d}(Z)=Res_Y(T_n(Y),Z+P_d(Y)). Its multiplicity at b equals the number of trace-zero parameters mapping to b, and hence half the size of the derivative fibre over b.

Consequently δ(n,d)≤4 if and only if R_{n,d} divides (Z^q+Z)². Equivalently, gcd(R_{n,d},∂R_{n,d},∂^[2] R_{n,d})=1, where the last operator is the second Hasse derivative. At a root of multiplicity exactly 1 or 2 the corresponding Hasse derivative is nonzero. At a root of multiplicity at least 3 both displayed derivatives vanish.

The resultant can be tested without constructing it. For each monic irreducible p dividing T_n, set s=deg(p), y=Y mod p, and let h_p be the binary minimal polynomial of P_d(y). All s conjugates of y lie in GF(q). Their images traverse all r=deg(h_p) conjugates of P_d(y), each exactly s/r times. Therefore

    R_{n,d} = ∏_{p|T_n, p irreducible} h_p^(deg(p)/deg(h_p)).

For a given irreducible h, define E_h as the sum of those degree ratios over h_p=h. Each of the deg(h) roots of h has exactly 2E_h preimages, and an irreducible absent from the product has none. A single E_h≥3 is a certificate for a six-input fibre. One needs at most three parameter polynomials for such a certificate. The existence of an eligible certificate is necessary and sufficient. This criterion individually decides H4's defective-fibre conclusion at a specified (n,d). It does not prove that every nonstandard unit has an eligible certificate.

## Certificates that persist in degree and exponent

For any irreducible p of degree s, its root y has absolute trace ε in its own field GF(2^s), equal to the coefficient of Y^(s−1) in p. Put L_p=s if ε=0 and L_p=2s if ε=1. The polynomial p divides T_n exactly when L_p divides n. Indeed, to lie in GF(2^n) requires s|n, and the trace in GF(2^n) then equals (n/s)ε. The solutions of X²+X=y lie in GF(2^{L_p}). At p≠Y both solutions are nonzero, so P_e(y)=P_d(y) whenever e≡d mod 2^{L_p}−1. At p=Y the same conclusion holds for all positive exponents because P_d(0)=1.

For a certificate consisting of p₁,…,p_j one may take L=lcm_i L_{p_i} and M=lcm_i(2^{L_{p_i}}−1). The same fibre lower bound holds for every multiple n of L and every positive exponent e congruent to d modulo M. When gcd(d,2^L−1)=1, it holds for the fixed exponent d in infinitely many even permutation degrees provided L is even. For instance take n=L(1+kφ(d)), so 2^n≡2^L mod d when d is odd.

## The twenty exponents invisible at output one

The W104 fixed-output calculation found that exactly twenty of the 340 odd integers 1<d≤1023 prime to 3 have normalized output-one fibre exactly four at every even permutation degree. Of these, 19 have a certified larger fibre at another output in an even permutation degree at most 14. The following rows give the smallest even permutation degree with a defect for these exponents, using complete spectra in all preceding eligible degrees.

| Smallest degree | Fixed exponents |
| --- | --- |
| 8 | 7, 13, 73, 329, 371, 847 |
| 10 | 115, 119, 145, 175, 215, 245, 325, 455, 545, 595, 805 |
| 12 | 187 |
| 14 | 665 |

The remaining exponent is 5. Its normalized derivative is x⁴+x+1. The kernel of x↦x⁴+x is GF(2^{gcd(2,n)}), of size four at every positive even n. Every nonempty fibre therefore has four elements, including the fibre over 1.

Together with the earlier compatible output-one certificates for the other 320 exponents, this proves that for every odd 5<d≤1023 prime to 3, infinitely many even n satisfy gcd(d,2^n−1)=1 and δ(n,d)≥6. It leaves open the classification for remaining individual degrees as well as for exponents beyond the finite range. A fixed exponent can represent a standard family in some other degree.

For a short example, take p=0x16a5 (binary coefficients in ascending bit positions), an irreducible polynomial of degree twelve with trace-zero roots. For d=187, h_p=0x1f has degree four. One parameter polynomial alone therefore certifies six solutions over each root of h_p. In GF(4096)=GF(2)[Y]/p the six field elements represented by the integers 954, 955, 684, 685, 821 and 820 all give output 0xc4e. These are three translated pairs from the three fourth-Frobenius conjugates of 954. Every n divisible by 12 and every positive e≡187 mod 4095 inherit them. Since gcd(187,4095)=1, the fixed exponent gives infinitely many eligible degrees.

For d=665, a three-polynomial certificate at n=14 has parameters 0x420d, 0x46cf, 0x477f and output minimal polynomial 0x4261. All four binary polynomials have degree 14. The three distinct parameter orbits each contribute one centre over each root of the output polynomial. This certificate applies to every n divisible by 14 and every positive e≡665 mod 16383.

## Reproduction

Run python3 orbit_certificates.py from this directory. The program computes irreducibility through repeated binary polynomial squaring and gcd, and computes P_d(Y) as the linear coefficient of X^d modulo X²+X+Y. Each minimal polynomial is obtained by multiplying out its distinct Frobenius conjugates. orbit-certificates.json records all degree and exponent moduli, irreducible parameters, output minimal polynomials and weights.

The program independently compares the entire output multiplicity histogram with direct enumeration in GF(2^n) at 103 (n,d) pairs in degrees 2 through 12, and repeats that comparison at the first defective field for each of the 19 certificates, including degree 14. The enumeration computes (x+1)^d+x^d directly, with exponentiation in one binary polynomial quotient and no parameter orbits. The first-degree search starts at 4, since at degree 2 the whole field has four elements.

## Descent over odd relative extensions

W23 already formalized odd relative degree descent in OddDescent.lean. The orbit-centre proof gives the same restriction and the multiplicity lower bound below. Suppose δ(n,d)≤4 and r|n. If b= D_d(x) belongs to GF(2^r), the Frobenius x↦x^(2^r) acts on its at most two pair centres. Its square fixes the centre x²+x. Hence x^(2^(2r))+x is in GF(2). If n/r is odd, the same Frobenius already fixes the centre, since it has odd order. The two input points also form an odd-order stable set of size two and are individually fixed. Every preimage of every subfield value therefore lies in the subfield itself. A single x outside GF(2^r) with D_d(x) inside that subfield proves a fibre with at least twice the smallest prime factor of n/r when n/r is odd. Its Frobenius orbit on centres has a nontrivial odd length dividing n/r.

In particular, if n≡2 mod 4 and d is a unit modulo 2^n−1, the absence of an output-one obstruction leaves a second test: neither non-rational member of GF(4) can occur as output at all if δ≤4, since D_d takes the constant value 1 on GF(4). Testing whether D_d(X)²+D_d(X)+1 has a root in GF(2^n) is sufficient to disprove δ≤4 at these degrees. This follows from the orbit argument without a complete census.
