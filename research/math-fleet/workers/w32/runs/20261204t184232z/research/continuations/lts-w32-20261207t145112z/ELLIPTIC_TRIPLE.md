# Elliptic triple-height fold and primitive multiblock replicas

Research only. This gives actual triple pinned collisions at unbounded rational heights and arbitrary denominator, followed by an exact balanced full-cross-palette CRT construction. The palette remains linear or worse. Not the root.

## 1. Three distinct heights on one far circle with fixed horizontal coordinates

Use E: y^2=x^3-576x=x(x-24)(x+24) and P=(25,35). It is nonsingular and P is rational. The doubling formula gives x(2P)=1442401/4900, not an integer (numerator coprime to 70). By the standard Nagell-Lutz theorem (Silverman, Arithmetic of Elliptic Curves, Ch. VIII; also https://planetmath.org/NagellLutzTheorem), P is not torsion. The real projective curve E(R) is a compact topological group under its group law. From a convergent subsequence of distinct positive multiples of P, consecutive differences give nonidentity multiples tending to O. Their doubles also tend to O and are nonidentity. The affine x coordinate along them tends to +infinity: bounded x implies bounded y and cannot converge to O.

For an affine point (z,y) with y !=0, for any of the three roots e and the other two e',e'', the elementary doubling identity is

 x(2(z,y))-e = [((z-e)^2-(e-e')(e-e''))/(2y)]^2.

This follows by substituting the tangent slope (3z^2-576)/(2y) in x(2Q)=slope^2-2z and using y^2=z^3-576z. Thus for arbitrarily large D=x(2kP)+25 there are positive rational h_1,h_5,h_7 with

 1+h_1^2=25+h_5^2=49+h_7^2=D.

Write h_i=A_i/q in lowest terms. All three reduced denominators are the same q, because each h_i^2=D-i^2 has the same reduced denominator as D, and taking a rational square squares the reduced denominator. As D increases, q goes to infinity, since distinct h_i approach one another and bounded-denominator rationals have a uniform positive separation. At every row k the points (1,h_1+k),(5,h_5+k),(7,h_7+k) are on one circle around (0,k). Unlike the previous two-column conic this is a genuine three-height fiber at fixed horizontal gaps.

## 2. Exact internal palette for fixed r and sufficiently large D

Take even r>=2, four columns x=0,1,5,7, heights h_0=0,h_1,h_5,h_7 and phases (0,1,1,1). Put the points (x_i,h_i+k), k=0..r-1, in color k+phase_i modulo 2. They are disjoint, balanced n=2r. Actual complete cross values depend only on column pair and row difference t; every allowed t in [1-r,r-1] occurs.

Within columns there are r/2 positive odd-square differences. Between column 0 and target columns, t is even (r-1 choices), and values are D+2h_i t+t^2. For fixed r as T=sqrt(D) grows, h_i=T+O(1/T). Distinct t give differences 2T(t-t')+O_r(1), eventually nonzero. For the same t!=0, distinct h_i give distinct values; t=0 is the common triple. The union is exactly 3r-5 values.

Between target columns i<j, t is odd (r choices) and the values are (j-i)^2+t^2+2t delta+delta^2, with delta=h_i-h_j=(j^2-i^2)/(h_i+h_j)>0. The expansion is (j-i)^2+t^2+t(j^2-i^2)/T+O_r(T^-2). Distinct integer leading terms separate. If leading terms coincide, the first-order coefficients can coincide only if t(j^2-i^2)=t'(j'^2-i'^2). The squared-gap increments for (1,5),(5,7),(1,7) are 24,24,48. For different increments, equality requires one odd t to be twice the other, impossible. For the same increment it requires t=t'; the two distinct adjacent pairs have different horizontal squared gaps (16 and 4), so their leading terms cannot also coincide. Within a single pair equal coefficient requires identical t. Within-column values have zero coefficient, distinct from nonzero odd t times increment. Thus the target-target union has 3r values and is disjoint from within-column values for large T. The column-zero-to-target values diverge whereas the others remain bounded for fixed r. Hence the exact complete internal palette is

 K0 = r/2 + (3r-5)+3r = 13r/2-5.

The asymptotic is at fixed r, with a rational elliptic point chosen sufficiently far for each r. For any finite elliptic point the actual palette is obtained directly, not inferred from the expansion. It is primitive after clearing q: vertical row difference q and the mixed squared distance q^2+A_1^2 occur and have gcd 1.

## 3. Primitive full-coverage replication with arbitrary separated blocks

Use P0>=3 replicas, horizontal origins X_j=20*2^j, common integer scale C>0, and integer vertical translations H_j. Points (q C (X_j+x_i), H_j+C(A_i+q k)), same phases. Each color has n=2P0 r. Within-replica palette is a common scaled K0. For a pair j>l, cross labels (dx,dy)=(X_j-X_l+x_i-x_u,A_i-A_u+q t), with t+phase_i-phase_u odd, are all realized. Same-type labels collapse to r labels (odd t); the six ordered pairs involving 0 contribute 6(r-1); six ordered distinct target pairs contribute 6r. All distinct because the nonzero horizontal differences +/-1,+/-5,+/-7,+/-4,+/-6,+/-2 are distinct for ordered distinct types. Thus L0=13r-6 labels per replica pair. All horizontal gaps are positive; differences of distinct powers of 2 distinguish replica gaps and multiples of 20 separate the offsets in [-7,7]. 

In each separated dyadic split-prime block avoiding primes dividing q, reserve one prime for C (product of reserved primes), and allocate at least one different remaining prime to every label at every replica pair. Allocate extras arbitrarily, e.g. cyclically. For p assigned to (j,l,dx,dy), choose i_p with i_p^2=-1 mod p and prescribe H_j=H_l-C dy+i_p q C dx mod p. Set H_0=0, H_1=1 mod C. Solve sequentially by CRT, with modulus C Q_1 for j=1 and Q_j for j>=2, where Q_j is product of primes allocated to larger replica j. Every complete mixed pair has some prime divisor in every block; internal pairs use the reserved prime. Every assigned prime really divides its designated actual distance. Internal gcd=C^2; a cross distance from replicas 1 and 0 is 1 mod C, so full gcd=1.

Choose each H_j in its CRT class avoiding all equalities between newly introduced monic squared-distance quadratics in H_j and each other or earlier distances. They are distinct polynomials: equal linear terms and constant terms force the same positive horizontal gap and same vertical shift; the gap first determines replica pair and type difference, and the shift determines row difference. Different old values are constants. At most two real roots per comparison, so at most K^2 forbidden integers in the CRT class for total K=K0+binom(P0,2)L0. This proves the exact actual full palette K, not just an upper envelope. The full CRT period is M=C product Q_j. For fixed template and P0, physical height is bounded by O(q C max X_j+C max A_i+q C r+(K^2+1)max(C Q_1,Q_2,...)); ratio to M tends to 0 as block primes grow because every omitted Q_l contains a prime from every block. This is relative period sparsity only. Taking all split primes in sufficiently large dyadic blocks makes the sum(log p/p) per block tend to (log 2)/2 by PNT in arithmetic progressions; arbitrarily many separated blocks give arbitrary weighted mass. Finite tests use selected finite block subsets, not a claim of divergence in a finite sample.

For fixed P0 this exact K is linear in n, and increases with P0/n balance. It cannot itself solve the balanced little-o root. It demonstrates a genuine high-denominator triple collision at every pin of the zero column, surviving primitive multiblock replication. No claim of novelty relative to the literature. External group-law/Nagell-Lutz inputs and all Lean arithmetic extensions remain research-only.
