# Complete third-gap groups exclude ten marked six-root cores

Take the normalized three rows of the index-eight or index-nine family and let the two rows at the smaller absolute indices be the reference rows. Their unnormalized lower entries are L_n,L_m. The positive cubic difference between these two lower roots is also the difference between their two upper roots. Scaling the four entries by one rational factor makes this gap a positive cube-free integer D. Crucially it depends on n,m and the generator, with no dependence on the large pivot k.

Write P=(a,−b), Q=(c,−e) on the resulting E_D, choosing the order so that a³−b³=c³−e³=D>0. The following ten curves have E_D(Q)=ZP+ZQ. The two points are recovered exactly in third_gap_full.py, beginning with the original small integral generator (A,−B), then scaling its two indicated signed multiples.

| k and neighbor indices | A/B | Cube-free D | Forced m²+n² cap for S=mP+nQ |
|---|---:|---:|---:|
| −8,1,2 | 24/23 | 197576422338812257 | 48 |
| −8,1,2 | 25/24 | 325901903131447201 | 48 |
| −8,1,2 | 27/26 | 836245995377617657 | 49 |
| −8,1,2 | 30/29 | 3030940656598154041 | 48 |
| −8,1,2 | 31/30 | 4522726278832964761 | 48 |
| −8,1,2 | 32/31 | 246743546953848211 | 50 |
| −8,1,2 | 34/33 | 13949573763238465177 | 48 |
| −8,1,2 | 35/34 | 735444421661375803 | 49 |
| 9,1,−3 | 5/2 | 1165572812023059853 | 21 |
| 9,1,−3 | 26/11 | 8668990236216377608468090364087520067 | 19 |

For each row *no new normalized axis root x>1 with H(x)≤H(r)* completes the three columns, where r is the marked initial pivot. These are complete exclusions for the ten cores with this height ordering. A fourth root with greater height is an open possibility.

## Rank bound by a pair of 3-isogeny descents

Use the dual pair E: Y²=X³−432D² and E': Y²=X³+16D². For the rational and Eisenstein descent homomorphisms on E' and E, respectively, the product of the two image sizes equals 3^(rank+1). Their implementing functions can be taken as Y+4D and Y+12D√−3, respectively, modulo cubes. See Cohen and Pazuki, *Elementary 3-descent with a 3-isogeny*, Definition 1.3 and Proposition 2.2. [Author manuscript](https://arxiv.org/pdf/0903.4963).

In the ten rows all primes dividing D are 1 modulo 3, the largest prime factor is at most 5,302,651, and D is coprime to 6. The rational classes can be represented by a=∏q^e_q, with 0≤e_q<3. In fact at a prime p not dividing D the two factors Y±4D with product X³ force zero valuation modulo three unless p divides 8D. At p=2 the same follows from the three term valuations of aU³−a⁻¹V³=8DW³, since v₂(8D)≡0 modulo three forces e=0. Write δ=v_p(D) and use a cubic residue character χ_p on F_p. A necessary condition at p|D is

    χ_p((a/p^e)^δ · (D/p^δ)^(-e)) = 1,   e=v_p(a).

Indeed in aU³−a⁻¹V³=8DW³, precisely two of the exponents e,−e,δ agree modulo three for a primitive local solution, and those two terms of minimal valuation must cancel. The unit 8 and any sign are cubes. These linear conditions over F₃ bound the number of eligible rational classes by three for each listed D. The optionally implemented test modulo 27 does not change this number in any of the ten cases.

Over the class-number-one Eisenstein ring Z[ω], choose π_q with π_q conjugate(π_q)=q. The norm of Y+12D√−3 is a cube. Thus at ramified or inert primes its exponent is zero modulo 3, while at split primes outside D the conjugate factors are coprime up to primes of 2·3·D and their product is a cube. Consequently the Eisenstein classes are represented by

    a=ω^h ∏_{q|D} (π_q/conjugate(π_q))^e_q.

At a split q reduce modulo π_q, identifying the residue field with F_q. Character exponents satisfy the same displayed local formula as the rational case, with D/p^δ replaced by 24(D/p^δ)√−3, the normalized unit of twice the imaginary constant. Locally this follows by taking the difference between the conjugate factors, which are a cube times a and a cube times a⁻¹. The normalized residue of (π_q/conjugate(π_q))/q is conjugate(π_q)^(-2). The residue of √−3 is 1+2ω. These give the explicit finite matrix in third_gap_descent.py. Exactly nine classes pass. Thus 3^(rank+1)≤27 and rank≤2. This argument uses necessary local conditions and makes no assumption regarding finiteness of a Tate–Shafarevich group. The field generators π_q are obtained by the elementary identity q=x²+3y²=(x+y+2yω)(x+y+2y conjugate(ω)), with Cornacchia's algorithm returning checked x,y.

The explicit q(P),q(Q),q(P+Q) ordinate-height intervals bound the least eigenvalue of their Gram matrix strictly above zero, proving the lower rank bound two. The rational torsion is trivial for every cube-free D>2 in the list. The full-rank lattice even has saturation index one without any reduction-prime search. For any rational nonidentity Fermat point (a'/c,b'/c) in primitive projective coordinates, a'³+b'³=Dc³ and gcd(a',b')=1. The denominator of (a'³−b'³)/(a'³+b'³) is divisible by D/gcd(D,2), since the gcd of the sum and difference of the two cubes divides two. Every nonzero vector in the full rational lattice thus has squared norm q≥bitlength(D/gcd(D,2))−4. The planar Hermite bound, together with the two computed individual norm upper bounds, shows that the integer saturation index is at most one in all ten rows. The exact inequalities and values are in third_gap_full.log.

## All height-eligible completions

Let s_lo and s_hi be the normalized lower roots for these two rows in increasing order. For a candidate x on the third column the other roots obey z_lo³=x³+s_lo³−1 and z_hi³=x³+s_hi³−1. Their ordinate on the small-gap Fermat curve, invariant under scaling, is

    w(S)=[2x³+s_lo³+s_hi³−2]/[s_hi³−s_lo³].

After clearing common denominators write this as (Ax³+B)/C. Then H(w(S))≤max(|A|+|B|,|C|)H(r)³ whenever H(x)≤H(r). The universal canonical bound and the least Gram eigenvalue give the listed exact norm caps. Every nonzero signed integer coefficient pair satisfying its cap was tested. To lift a point we used the exact rational cube test on z_lo³−s_lo³+1, then compared all nine entries if required. The test itself imposed no upper bound on the reconstructed x. There were no new positive roots among the entire enumerated sets. The reason that the set of coefficient pairs suffices is precisely the height ordering in the statement.

For comparison the initial seeds A/B=23/22 and 7/3 have third gaps 4340609620482331 and 1970352794078188457860, respectively. Their same 3-isogeny local bounds are rank ≤4 and ≤5, leaving their full rational groups undetermined. The two-generator positive-height Gram matrices on these curves prove rank at least two.

To reproduce the ten classifications from cube-research/global2:

    python third_gap_full.py
    python third_gap_specialize.py

The four-entry cores at 35/34 and 5/2 separately have rank-one horizontal Fermat twists (3571 and 117). Moving both additional directions on those four-entry cores permits different horizontal pivots and is a distinct investigation.
