# Exact frequencies for the Eisenstein triangle family

Let ω be a primitive cube root of unity and π=1−ω. The sites are
Σ_{j=0}^{m−1} b_j π^j+π^m t for b_j∈{0,1} and t∈{0,1,−ω}. There are 3·2^m sites. The proved ternary grade equals the position of the first unequal binary digit, or m for two distinct tips of the same word.

For each grade take its largest realized squared length. Its unordered multiplicity is 2^k for 0≤k≤m−2, 2^m for k=m−1 when m≥1, and 3·2^m for k=m. This proof uses a small exact integer certificate. The transfer of the twelve-sector argument into Lean is pending.

## Oriented pairs of grade zero

For m≥1 orient each pair so that the source has b₀=1 and the target has b₀=0. This counts each unordered pair once. A possible difference vector D is 1 plus a sum of contributions from the m−1 later binary digits and from the two terminal tips. The jth binary contribution can be −π^j, 0, or π^j. The terminal contribution is π^m(s−t).

Write Q(x+yω)=x²−xy+y² and B(U,V)=Q(U+V)−Q(U)−Q(V). If D maximizes Q and Y is a different available difference, then B(D,Y−D)=Q(Y)−Q(D)−Q(Y−D)<0. Thus D is the unique maximizing difference vector for the linear functional B(D,−). A small perturbation of this normal preserves all strict inequalities because the set is finite. Choose the perturbation away from the finitely many directions perpendicular to a digit or a terminal side.

Each free digit must then take its unique choice of opposite source and target bits, determined by the sign of B(n,π^j). The source terminal tip uniquely maximizes B(n,π^m s), and the target uniquely minimizes it. The grade-zero orientation and these independent strict choices determine one unordered pair. This also handles potential collisions of two representations of the same difference.

Multiplication by π rotates by −30 degrees and scales by √3. The three unoriented terminal side directions differ by multiples of 60 degrees. All directions where a digit sign or a terminal comparison can change are multiples of 30 degrees. The twelve normals π^i(4+ω) for i=0,…,11 represent the twelve open sectors. The initial normal lies strictly between 0 and 30 degrees since 4+ω=(7+i√3)/2. It suffices to examine one difference vector D_i(m) per sector. If two sectors give the same pair, it is counted once.

## Finite exact certificate

Fix r=0,…,5 and m=r+6q with q≥1. Put X_i=D_i(r+6), Y_i=D_i(r+12), V_i=Y_i−X_i. Since π^6=−27, the maximizing signed contribution of digit j+6 is 27 times that of digit j. The terminal contribution at m+6 is 27 times the one at m because the highest and lowest tips exchange roles when multiplied by a negative real.

Consequently D_i(m+12)−D_i(m+6)=27(D_i(m+6)−D_i(m)). To see this directly, D_i(m+6)−D_i(m) is the sum of the six newly available signed digit vectors plus 26 times the old terminal difference. Every one of these terms scales by 27 in the next six-digit increment. Summing the geometric progression gives D_i(m)=X_i+zV_i with z=(27^(q−1)−1)/26≥0.

For r=0,…,5 the winning sectors are respectively 11,0,1,2,3,10. For each other i the quadratic polynomial Q(X_w+zV_w)−Q(X_i+zV_i) has nonnegative quadratic and linear coefficients and strictly positive constant term. Its three coefficients are Q(V_w)−Q(V_i), B(X_w,V_w)−B(X_i,V_i), and Q(X_w)−Q(X_i). The adjacent Python checker evaluates all 66 triples with integer arithmetic and prints them. It also checks m=1,…,5 directly, counting distinct maximizing tip-and-word labels. Hence grade zero has exactly one maximizing unordered pair for m≥2 and exactly two for m=1.

## All grades

For k<m, a grade-k pair belongs to a unique common binary prefix of length k. Removing that prefix divides Q by 3^k. Every one of the 2^k prefixes contains a copy of the same residual grade-zero problem of depth m−k. Their maximizing pair counts add. At grade m the endpoints are distinct tips of the same word. Each of the 2^m equilateral triangles contributes three unordered sides, all of squared length 3^m.

The result pertains to this explicit family. The unbounded Erdős 132 conjecture quantifies over every finite planar configuration.
