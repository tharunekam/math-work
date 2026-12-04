# Fixed rational input functions on the mixed Pell family

Let W²−27z²=1, t=z², and (a,b,c)=((t−1)/4,t,(9t−1)/4). If a fixed rational function x∈Q(z,W) gives a positive integer x with (1+ax)(1+bx)(1+cx) a square at infinitely many positive integral pairs (z,W) with z odd, then x is either 3 or 36z²−12. Each gives the indicated property at every such pair. The conclusion concerns fixed rational functions on this family. It allows isolated integer inputs on individual fibers, including inputs that no fixed rational function attains infinitely often.

The reduction to a finite list of homogeneous linear systems is detailed in `height-and-squareclasses.md` at commit 00388f8f71e133e3d2d0c006a4b20a906caa101a, path `research/math-fleet/workers/w10/runs/20261204T2045Z-mixed-pell-section-audit/`. That proof is by a separate contributing agent. With u=(W+1)/z, h=u²−27, z=2u/h and W=(u²+27)/h, it shows that x=N/h^d, where d=0 or an even integer 2,…,34, deg N≤2d, and gcd(N,h)=1 for d>0. A Bezout/norm argument forces regularity away from the two conic infinities. The normalization and Siegel's theorem force all zeros of odd order of the square under consideration to lie at these infinities. Four function-field S-unit ratios bound d+2 by 36. The sign of the middle squarefree part at u=0 excludes odd d. Consequently the full product is a square in Q(u).

Put n=d+2 and A=h²+12u². At most one of the following two allocations (indexed by α=0,1) can occur:

    h^n+4u²N                  = A^α Y²,
    4h^n+(4u²−h²)N            = A^α Y1²,
    4h^n+(36u²−h²)N           = Y3².

Here Y is monic of degree n−2α, deg Y1≤n−2α, deg Y3≤n, and Y does not vanish modulo h. The shared factors arise at the four roots of A and of h²−20u², plus the possible point u=0. Evaluating the two squareclass ratios at u=±√27 excludes a factor u by its negative norm, and product positivity excludes h²−20u². At z=1/3 where c=0 the third factor equals 1, fixing its rational scalar class as a square; the first scalar agrees. See the cited reduction for the complete argument.

Eliminating N gives modulo h^n

    Y1 ≡ S1 Y,    S1² = 1−h²/(4u²),
    Y3 ≡ S3 Y,    S3² = (9−h²/(4u²)) A^α.

Use S1(√27)=1, S3(√27)=3·18^α. Changing signs of Y1,Y3 permits these choices. The roots lift uniquely because the derivative of the square map is a unit at either nonzero residue. Rational coefficients ensure that the congruence at the conjugate root also holds. The exact vector of coefficients of Y,Y1,Y3 thus belongs to the kernel of a homogeneous rational matrix with 3(n+1)−4α columns.

For the rank certificate, take p=43 and separately p=53. In each case 27 is nonsquare modulo p. Expand u=ν+s, ν²=27, in F_(p²)[s]/s^n. Taylor coefficients are computed by multiplication, inversion and square-root recursion with initial values fixed as above. For each of the two displayed congruences the n coefficients split into 2n scalar equations over F_p. A primitive nonzero rational solution over Q can be scaled so that it has an integral nonzero reduction at p. The rational local series are p-integral because the evaluated inverse and square-root denominators are p-units. Thus the modular nullity is an upper bound for rational nullity; in particular full column rank excludes every candidate.

At both primes the only cases of scalar class 1 with nonzero nullity are

| Pole order d | α | Nullity |
| --- | --- | --- |
| 0 | 0 | 3 |
| 0 | 1 | 1 |
| 2 | 0 | 2 |
| 6 | 0 | 1 |

Both α cases for each other even d in 0,…,34 have full rank, except as listed. The previous quadratic-section theorem in `README.md` handles d=0,2. The degree-six row is computed over Q as follows.

For d=6, n=8, α=0 the true kernel has dimension at most one. An exact rational kernel vector is obtained with Y a polynomial of degree four in h (degree eight in u). Expand S1=(1−h²/[4(h+27)])^(1/2) and S3=3(1−h²/[36(h+27)])^(1/2) through h⁷, and impose that the h⁵,h⁶,h⁷ coefficients of S1Y,S3Y vanish. The vector normalized by the monic condition has

    Y=h⁴−160h³−3168h²+62208h+839808.

The corresponding truncated products give Y1,Y3 of degree ≤4 in h; the two congruences hold exactly modulo h⁸. This vector spans the rational kernel by the modular upper bound. The middle equation forces the candidate input

    x = 16(W²−16)(2W²−29)(2W²−5)/243.

It fails the first square equation at W=26, z=5, x=77443520: 1+6x=464661121 lies strictly between 21555² and 21556². This proves it cannot be a rational square section, completing the theorem. For an even stronger specialization check, put v=W², F1=1+ax and F3=1+cx. The middle factor is (8W⁴−136W²+209)²/81², and

    2187² F1 F3 = Q(v)²+R(v),
    Q(v)=16v⁴−784v³+12228v²−68608v+68893,
    R(v)=−3888(4832v³−130128v²+990888v−1372625).

For v≥10⁶ the polynomials Q, −R and 2Q+R−1 have strictly positive coefficients after substituting v=10⁶+s. The displayed integer is therefore strictly between (Q−1)² and Q². Exhausting 1<W<1000 with W²−1=27z² and z positive odd gives only W=26; there its difference from the square of its integer square root equals 892568066720. Hence this degree-six candidate never adds an input on any positive odd integral fiber, even at an isolated specialization.

Files `pade.py`, `pade-43.json` and `pade-53.json` reproduce both full rank computations. The JSON also retains provisional scalar-class-3 columns, which the reduction shows are unnecessary. Run `python pade.py 34 43` and `python pade.py 34 53`. Run `python degree_six.py` to obtain `degree-six.json` with the exact kernel witness, both square congruences, the explicit positive-coefficient bounds and the finite low-fiber check. All the higher-degree calculations are subsequent to the four-fiber complete search, which is separate evidence.
