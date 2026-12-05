# Kasami restriction with a normalized torus exponent

Let K=GF(2^m), L=GF(2^(2m)), m=2 mod 4, M=2^m−1. Suppose d is one modulo 2^m+1 and is b=2^a(ρ²−ρ+1) modulo M, where ρ=2^j and gcd(j,m)=2. The orbit conventions allow Frobenius conjugation and, when d is a unit, inversion. Write D=ρ²−ρ+1, 2h=b−1 modulo M. Then x^d=x N(x)^h for nonzero x. This note gives a uniform exclusion range and certified subfield exclusions in the complementary parameter space. It does not resolve all varying j,a,m.

## Four ground sheets and the conic

The integer ρ+1 is prime to M, since ρ has odd order on K. For x∈K let u,v be the unique (ρ+1)-st roots of x,x+1, and let z=u/(u+v). Conversely x=z^(ρ+1)/V where V=z^ρ+z+1. The denominator is nonzero: the relative trace of z^ρ+z to GF4 vanishes while that of 1 is one. For every λ∈GF4,

    xλ=(z+λ)^(ρ+1)/V,      xλ+1=(z+λ+1)^(ρ+1)/V.

All four xλ are distinct. Their common D-power derivative is (z^(ρ³)+z+1)/V^D by (ρ+1)D=ρ³+1. Thus every actual output of F(x)=x^D+(x+1)^D on K has at least four ground inputs. The g=4 differential spectrum of the Kasami function is also a special case of Hertel, “On the differential uniformity of power functions” (2005), Theorem 1, https://eprint.iacr.org/2005/436.

If g=gcd(b−1,M)>1, the radial norm theorem in runs/norm-trace-census/THEOREM.md gives Δ≥g²+1. In particular every even a is excluded because b≡1 mod 3. Otherwise, for a ground parameter x and y=F(x)^(2^a), set s=F(x)^(2^a/(b−1)) using the inverse modulo M at nonzero F(x). If Tr_K(s)=1 then n=s² has trace one and n^h=y. Each root ξ of ξ²+ξ=n belongs to L outside K, with ξ^(2^m)=ξ+1 and N(ξ)=N(ξ+1)=n, giving the same output y. The four original ground inputs and these two nonground inputs yield Δ≥6. All computations in the accompanying certificates use the raw Kasami derivative on the actual ground inputs.

## A varying-parameter theorem from a tame cover

Choose a nonzero odd signed integer t congruent to 2^k(b−1) modulo M for some k. Let P=ρ(ρ−1). If t<0, or t>ρ, then the normalized ambient power has Δ≥6 whenever

    2^(m/2) ≥ 4 P |t| + 4.

Assume g=1 by the preceding radial bound. Over K consider Z^t=F(X) and U²+U=Z+c for any c of absolute trace one. At any affine point above a nonzero value of F the trace of Z is one; s=Z^(2^(k+a)) satisfies s^(b−1)=F(X)^(2^a) and has trace one. The original conic argument applies.

Over algebraically closed constants, F has P distinct simple roots since its zeros satisfy ((X+1)/X)^D=1, and D is odd. Thus the Kummer cover is geometrically integral of degree T=|t|. Put r=gcd(P,T). Over infinity it has r geometric places; over each of the P finite zeros it has one. Its genus g0 satisfies 2g0−2=(P−1)T−P−r by tame ramification. If t<0, Z has a simple pole at each finite zero; adjoining the Artin–Schreier root is geometrically connected and yields 2g1−2=2(P−1)T−2r. If t>ρ, expand at infinity with the uniformizer chosen so that X=w^(−t/r), possible by tameness. The highest two powers occurring in F are P and P−(ρ−1), since the two least nonzero bits in D are 0 and j. Consequently the Laurent expansion of Z begins with a nonzero multiple of w^(−P/r), and every subsequent term has positive exponent since t>ρ. Passing to a reduced Artin–Schreier representative leaves a pole of odd order (ρ−1)/r, at each of the r geometric places, and no finite pole. This again proves geometric connectedness, with 2g1−2=2(P−1)T−2P−r+ρ−1. Both cases give g1≤PT+1. Above all finite zeros of F and infinity there are no more than 2(P+r) deleted points. The displayed field-size bound leaves a good K-rational point by Hasse–Weil.

Always available is t=2^aD−1 for odd a; for even a the radial argument was decisive. Taking t=D−2^(m−a) gives another option, since 2^(m−a)(b−1)≡t. If positive, the latter is >ρ as m−a is odd while 2j is even, so 2^(m−a)≤ρ²/2. In particular m≥2a+8j+6 suffices for all odd a. A different orientation replaces j by m−j and a by (a+2j) modulo m; this preserves b modulo M. These give genuine growing subfamilies in addition to every fixed pair (j,a).

## Finite anchors and all their odd multiples

The compact JSON represents each tested ground field by a monic binary irreducible polynomial in hexadecimal. Each orientation supplies seed words z, and a string indexed by all Frobenius rotations a. A digit points to its z; a minus character denotes the radial gcd test. The exceptional question marks occur solely in m=6. The replay checks Rabin irreducibility, produces a nontrivial cube root of unity, evaluates all four ground input words directly, derives s using a modular inverse, and verifies its absolute trace. It independently checks all orientation and rotation coverage. The auxiliary code also scans all 4096 ambient inputs for the exceptional residues. A witness in ground degree m0 transfers to any m with m/m0 odd when the j and a residues agree modulo m0: both 2^m0−1 and 2^m0+1 divide the corresponding ambient CRT moduli, so the original derivative restricts to exactly the certified exponent.

For each prime p from 5 through 61, every j with gcd(j,2p)=2 and every 0≤a<2p is excluded in ground degree 2p. The same holds for m0=18. Thus any m=2 mod 4 with 9|m/2 or any prime divisor 5≤p≤61 of m/2 has Δ≥6 for every such normalized Kasami exponent. At m0=6 the sole actual four-uniform residue is b=26, d=2861 modulo 4095, the Bracken–Leander class with orbit minimum 73=2^6+2^3+1. The conic test also misses b=38, d=3251, but here Δ=8: in GF2[X]/(X^12+X^3+1) target 78 has input words 2354,2355,3350,3351,3540,3541,3550,3551. The full scan checks both exact maxima. For higher m divisible by 6, this base anchor excludes every reduced residue except b≡26 modulo 63. The surviving congruence alone does not establish the existence of a four-uniform lift. These exclusions and the large-field theorem also apply to inverses of eligible ambient permutations by equality of the differential uniformities.
