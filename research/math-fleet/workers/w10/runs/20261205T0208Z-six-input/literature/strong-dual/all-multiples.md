# Effective height bound for the marked dual

The six specified marks are 0,a,b,c,−D,τa, where τa/a is a square. For each of nine explicit source parameters the following certificate rules out an integer target model carrying all six marks for every odd rotation j. Replacing a marked point or changing the parameter gives a different question.

In w=−D/y−1 the marks become infinity and five distinct affine fractions A_i/B_i in lowest terms. The branch points are −1 and the three roots p,q,q′ of w³−Uw²+αw+β with β>0. The choice of pole for a target fractional linear transformation is one of these four. In coordinates fixing the chosen pole at infinity any remaining transformation is affine. If its slope is 1/s, integer mark differences require |s|≤g, their positive rational greatest common divisor. All three finite branch values have the form O−s/k with positive integer k. Consequently their spread W is strictly smaller than |s|≤g, in either orientation.

For the fixed pole −1, set z=1/(1+w). The fixed mark differences have rational gcd g. The remaining branch points have real cubic

    (1−z)³−Uz(1−z)²+αz²(1−z)+βz³ = a₃z³+b₃z²+c₃z+d₃.

For three real roots, (b₃²−3a₃c₃)/a₃² is at most W². The code checks K(U)=b₃²−3a₃c₃−g²a₃²>0 on both intervals where the discriminant is nonnegative. The three simple rational discriminant roots are obtained by evaluating U at the original three source 2-torsion abscissae. A quadratic leading sign, evaluation at the three endpoints, and evaluation at the vertex if it lies in either interval certify the inequality. The cubic leading coefficient is nonzero for a nondegenerate marked fiber. This closes the fixed pole for all real-valued admissible U on each recorded fiber.

For any variable pole p=M/N in lowest terms with N positive, set z=1/(w−p), H=max(|M|,N). The marks become 0 and NB_i/D_i with D_i=NA_i−MB_i. Write B=max_i(|A_i|,|B_i|). For i≠j, gcd(D_i,D_j) divides the nonzero Δij=A_iB_j−A_jB_i by taking two integer linear combinations and using gcd(M,N)=1. The same identities prove that at most one |D_i| is less than H/(2B), since otherwise max(|MΔij|,|NΔij|)<H. Therefore

    g ≤ N·lcm(B_i)·∏_{i<j}|Δij|/∏_i|D_i| ≤ Eg·N/H⁴,
    Eg = (2B)⁴·lcm(B_i)·∏_{i<j}|Δij|.

For the first inequality, clear the common denominator lcm_i |D_i|. The cleared numerator gcd divides N·lcm(B_i), since the integers lcm_i|D_i|/|D_i| have gcd one. Also lcm_i|D_i| is at least the product of the |D_i| divided by the product of their pairwise gcds.

The unshifted remaining orbit coordinates satisfy q+q′=α/p+β/p² and qq′=−β/p. The product of the differences of their z images from z(−1) is

    [p²+(α−β)p+β] / [(p⁴−αp²−2βp)(1+p)²].

For the admissible odd rotations j≥3, all these differences and coordinate denominators are nonzero. A collision of two orbit abscissae or equality to a marked torsion abscissa would make jP torsion. The fixed coordinate −1 is the abscissa of P itself, so a collision there gives (j±1)P in the order-three subgroup. The first odd index j=1 produces a zero dual coefficient, and negative indices give the identical unordered orbit.

Let L be the common denominator of α and β. The nonzero numerator has absolute value at least 1/(LN²). The denominator has absolute value at most 4(1+|α|+2|β|)H⁶/N⁶. Each difference is at most W<g. Comparing the resulting lower and upper bounds gives

    (HN)² < 4L(1+|α|+2|β|)Eg².

To turn this into an index bound, all_multiples.py constructs the exact degree-four rational duplication map on the shifted w-line. Its two primitive integral homogeneous forms F,G have no common projective zero. In each chart, compute a rational polynomial Bézout identity for F,G equal to one. The least common multiple of the denominators of both identities bounds gcd(F(M,N),G(M,N)): homogenizing shows it divides this multiple times a power of N and times a power of M. On the chart where the affine argument is of modulus ≤1, the sum of the absolute coefficients in that chart's identity gives a reciprocal lower bound for max(|F|,|G|) relative to H⁴. The sum of the absolute coefficients in each original form bounds the maximum from above. Thus an explicit integer s satisfies |h(2Q)−4h(Q)|≤s for logarithmic height in bits. Telescoping bounds the difference between h and its quadratic limit h∞ by s/3. The usual canonical height theorem gives h∞(jP+iS)=j²h∞(P), since S is torsion. Doubling P twice already gives a positive rational lower bound at all nine specializations, proving infinite order and bounding the remaining finite j. Background: Silverman, The Arithmetic of Elliptic Curves, VIII.9, https://www.math.brown.edu/johsilve/AECHome.html .

For t=3 the largest possible odd j is 11. For t=31 and the seven larger-height parameters, j≤6. The direct replay then checks all 21 eligible odd j≥3 models, each through four poles and both orientations. Only t=3,j=9 passes the real-width preliminary screen. Its rational divisor lattice rules out every possible affine scale. These statements cover all j only for the designated six marks on those nine curves. The separate radius-two searches cover their explicitly generated point sets.
