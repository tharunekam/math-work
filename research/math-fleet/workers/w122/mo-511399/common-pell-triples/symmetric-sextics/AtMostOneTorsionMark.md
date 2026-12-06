# At most one independently translated named section on a positive integral chart

Consider the seven prescribed sections of the symmetric progression family. For every positive rational progression of three distinct squares, and every common positive integral chart, at most one distinct section label yields a positive integer input. Each section can have its own rational two-torsion translate and either sign. The affine origin and scale of the chart can vary. The argument applies to these seven labels and their torsion translates. [Seven sections](ProgressionFive.md) · [Unshifted exclusion](NoPrescribedIntegralMark.md) · [Generic group](FullGenericGroup.md)

Write the parameter as a reduced fraction 0<m/n<1, the three homogeneous roots as 0,p,q with p<q, and a translated abscissa as a reduced positive fraction A/B. A common positive integral chart requires an origin ρ>q such that k=A/(Bρ) is an integer at least two. The ratio at the second root is the integer j=k(A−pB)/(A−kpB). In particular A>2qB. The positive integer M=A−kpB satisfies (j−k)M=kpB(k−1), with gcd(M,B)=1 and gcd(M,p)=gcd(A,p). Therefore M≤k(k−1)gcd(A,p). Since M>kB(q−p) and k<A/(qB), this gives the necessary inequality

    q(q−p) B² < gcd(A,p) A.

An unshifted section is already impossible by the prescribed-mark theorem. The three other translations use the roots r=0,E,F in that polynomial order, before sorting E and F. On each section take the new abscissa r+(r−s)(r−w)/(Z−r). Its numerical value is N(m,n)/D(m,n) for integral forms of degrees k+16 and k, where k is 4 or 16. Their common gcd at primitive pairs is at most a computable C. The verifier factors the nonzero homogeneous resultants and lifts residues in both primitive projective charts at each resulting prime. Substituting the reduced fraction in the inequality and using gcd(A,p)≤p≤q gives

    (q−p)|D(m,n)|² < C |N(m,n)|.

For 2≤n≤255, all 19,819 reduced fractions are inspected by the first inequality and the size condition. Exactly 609 have one surviving label and 19,210 have none. The test is necessary, so these 609 are possible inputs before full divisibility tests.

For n≥256, bound the normalized polynomials on t∈[w/J,(w+1)/J] with exact integers. For each polynomial f of degree d, expand Jᵈf((w+s)/J) in s. Summing the negative and positive nonconstant coefficients separately gives enclosing endpoints on 0≤s≤1. As q≥(m²+n²)⁸, the same intervals can exclude |N|≤2q|D|. The absolute gap q−p is 64 times the product of n and nine homogeneous linear or quadratic factors. To lower bound it, one may keep every normalized bound, or replace any one normalized factor of degree h by n⁻ʰ, since its homogeneous value is a nonzero integer. The translated-coordinate inequality then has the positive exponent k−h of n, so substituting n=256 certifies exclusion for all larger n. The checker implements both tests without rounding.

The cover uses the 512 equal intervals, refining intervals 180, 181, 243 and 244 (zero indexed) into 64 equal pieces each. Exactly five cross-label pairs survive these necessary tests. Index a translated section by 3i+j, with i=0,…,6 for +a,−a,+1,−1,+c,−c,τ and j=0,1,2 for the three roots 0,E,F. For each surviving pair, factor the polynomial gcd G of the two unreduced numerators, then compute the indicated uniform bound C′ on the gcd of the two complementary integral factors.

| Indices | Degree of G | Sum of absolute coefficients of G | C′ |
| --- | ---: | ---: | ---: |
| 4,17 | 0 | 1 | 25,600 |
| 5,13 | 0 | 1 | 25,600 |
| 7,11 | 4 | 12 | 6,400 |
| 7,18 | 16 | 196,608 | 4 |
| 11,18 | 16 | 196,608 | 4 |

For two reduced rational abscissas the greatest rational common divisor is the gcd of their numerators divided by the lcm of their denominators. A common origin ρ cannot exceed this number. If deg(G)=h<16, the numerator gcd is at most C′‖G‖₁ nʰ < n¹⁶≤q. For the last two pairs, section 18 has denominator 16(m²−2mn−n²)⁴(m²+2mn−n²)⁴ before cancellation, and its cancellation factor is at most 4096. The first quadratic has absolute value at least n² and the second has nonzero integer absolute value at least one. Hence the lcm of the reduced denominators is at least n⁸/256. The greatest possible rational common divisor is at most 4·196608·256 n⁸ < n¹⁶ for n≥256. All five pairs contradict ρ>q.

Run `python3 verify-independent-torsion-chart-bound.py` with SymPy. It reconstructs the sections from the quotient map, calculates every gcd bound, exhausts the small parameters, certifies the interval cover and checks all five final comparisons.
