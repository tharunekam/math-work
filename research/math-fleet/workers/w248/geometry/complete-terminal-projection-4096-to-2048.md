# Exact distances of every lift of the entire level-2048 last sphere

Let π:G4096→G2048 be the actual signed reduction in the original four-mark Cayley graphs. The complete original terminal layer of G2048 has radius 54 and population 18 (spectrum bce5feb1, physical support f8e0845f). Every one of the 144 points upstairs projecting to that last layer has now been determined: 108 have length 54 and 36 have length 56. No point of length ≥57 projects to the last sphere. There are certified signed points of length 58 in G4096, so no farthest vertex at 4096 can project to a farthest vertex at 2048. This is independent of the as-yet-undetermined full diameter at 4096.

| Base points at level 2048 | Number of base points | Lifts at height 54 per point | Lifts at height 56 per point |
|---|---:|---:|---:|
| ±T^(±66) | 4 | 7 | 1 |
| ±T^(±512) | 4 | 6 | 2 |
| The three level-2048 last-kernel nilpotents and their negatives | 6 | 4 | 4 |
| The four irreducible final residues above the two nonlifting scalars 511I,513I mod 1024 | 4 | 8 | 0 |

The 18 base vertices themselves project to heights 0 (3 points), 2 (3 points), 44 (4 points), 48 (4 points), and 50 (4 points) in G1024. Its own six farthest signed vertices are exactly the three last-kernel nilpotents and their negatives, and all six reduce to ±I in G512. Thus successive dyadic terminal projections can behave differently even for the identical registered generating pair.

**Translation fibers.** For m=2048 and k=66,512,1024, enumerate the signed fiber over T^k. Normalize the projective sign to this exact residue. An integral word lift has coordinates

    A=1+m x,       B=k+m b,       C=m c,       D=1+m(t−x).

The determinant-one condition is equivalent to t≡kc mod m and b c=(t−kc)/m+x(t−x). For a candidate word of length ≤d, all signed entries have magnitude bounded by H=ceil((13481/10000)^(d+1)) and |A+D|≤ceil((13481/10000)^d)+1. This trace bound also includes parabolics, which must be retained for a nonidentity base translation. The exceptional c=0 gives A=D=1 and a pure T^(k+mb), included at its true integral projective length. For every other c and admissible t put v=(t−kc)/m and solve

    x²−t x−v = 0   (mod |c|).

After factoring |c| into prime powers, list its valid residues by CRT. For a small prime power s, the rational map x↦x²/(1+mx) mod s can be tabulated: any prime dividing 1+mx cannot divide x, so a nonunit denominator rules out a solution. For a large prime p (all remaining factors have exponent one), use the two roots of (2x−t)²=t²+4v. This includes a repeated root and zero roots as appropriate. Every x in the bounded diagonal interval is now covered without a group-wide BFS. Conjugating the inverse by diag(1,−1) switches A and D and preserves B,C and the marked length. We impose x≤t−x. For these even k and q=2, t is even, hence swapping x,t−x also preserves the upper relative code. The resulting b selects the exact fourth coordinate, whose magnitude is tested. Compute the exact integral word length of every admitted matrix as in dyadic-marked-kernel-4096-8192.md.

Through cutoff 60, the three searches inspected 3,531,742, 3,510,471, and 3,488,732 bounded actual integral lifts respectively. All eight residues above each target were found at 54 or 56, and the T^1024 values independently match the ordinary scalar-kernel search at 4096. Since these lengths are below the shortest pure integral candidate (66,512,1024), the two signed lifts have the same true length by toggling a rotation. The same algorithm at m=512 yields |T^66|=48 at level 1024. Seven small direct signed BFS comparisons for m≤32 give independent checks on the quadratic-residue search.

**Mixed scalar fibers.** The remaining four type-irreducible base matrices, after an overall sign, reduce to uI with u=511 modulo m=1024. For W=uI+m[[x,b],[c,y]] write U=(u²−1)/m and choose r₀ with U+u r₀≡0 mod m. The determinant forces t=x+y=r₀+m e, and

    b c=(U+u t)/m+t x−x².

The same trace and entry bounds now leave only a short list of e. Sieve all divisors of this quadratic by its roots modulo each allowable prime, just as for the identity kernel. The prime two is handled explicitly for both parities of t. Normalize x≤y and b>0 and put all four inverse/reflection images back into their actual residue cells. Integral parabolics cannot occur above a mixed scalar: the trace congruence u tr W≡u²+1 mod m² would require (u±1)²≡0 mod m², hence u≡±1 mod m. The entire enumerated 64-element fiber over 511I at 4096 has distances 44:24, 52:24, 54:16. At 2048 the eight-element fiber has six points of height 44 and two of height 54; all eight lifts of EACH of these two latter vertices have height 54. Negation accounts for the two other terminal points.

The attached data retains each of the 144 individual signed matrices, its exact height and a bounded integral determinant-one shortest representative. The verifier checks every witness determinant with integer arithmetic, its exact reduction, all 8-to-1 fiber populations, and the final 108/36 census. These exact results give finite upper-layer information for the original map; the global all-modulus sphere conjecture remains open.
