# A global near-linear bound for three-rich unit circles in polynomially bounded progressions

Let r and C be fixed. Suppose n distinct planar points lie in a set of the form

    g₀ + { z₁g₁ + … + zᵣgᵣ : zⱼ integers, |zⱼ| ≤ n^C },

with arbitrary real vectors gⱼ depending on n. The number U(P) of distinct unit circles containing three or more of the points satisfies

    U(P) ≤ O_{r,C,ε}(n^(1+ε))    for every ε>0.

This is uniform in the generators, includes sparse subsets, and makes no assumption on physical separation, diameter, or proximity to a circle. Simultaneously rescaling the generators and points gives the same bound for any one prescribed positive radius. In particular, for every fixed K and ε>0 the bound O_{K,ε}(n^(1+ε)) holds whenever |P+P|≤K n, where addition is actual vector addition of the planar sites. Translates do not affect that hypothesis. Green and Ruzsa's structure theorem puts such a set in a proper coset progression of K-bounded rank and size O_K(n); the additive group of the real plane has no nontrivial finite subgroup, so the progression has the required form. Its individual dimensions are bounded by its size.

The proof gives the same circle estimate when the 2n point coordinates, after a common translation, are values of integer polynomials in a bounded number of common real parameters, with uniformly bounded degree and coefficients bounded by a fixed power of n. A common denominator polynomial nonzero at those parameters can also be allowed by adjoining its reciprocal as one extra parameter, with the common polynomial identity imposed. Separate denominators for all individual sites would require an extra argument. All statements in this note are ordinary mathematics. The unrestricted theorem in Lean remains open.

## 1. Preserve the incidence data in a bounded-degree field

The coordinate description of the progression is linear in its 2r generator parameters after removing g₀. Choose one integer coefficient vector for each site. More generally let x_i(t) denote the specified pairs of bounded-degree polynomials. A fixed number of polynomial operations on a fixed number of these expressions preserves the bounds on degree and on coefficient bit size O(log(n+1)), with constants depending only on the format.

For each original rich circle choose three of its distinct contacts. They are noncollinear. For a chosen triple p,q,r write u=q−p and v=r−p, and set D=2 det(u,v). The numerator vector V=(|u|²v_y−|v|²u_y, u_x|v|²−v_x|u|²) gives the center p+V/D. Record D≠0 and the polynomial equality |V|²=D². Writing H=Dp+V, record for every two chosen circles the inequality |D' H−D H'|²>0. Also record |x_i−x_j|²>0 for each pair of distinct sites. These are integer polynomial conditions of fixed degree in a fixed number of real parameters. Only polynomially many are needed: even the elementary two-circle-per-pair bound gives O(n²) witnesses and O(n⁴) center comparisons. At the original parameters fix the full sign of every polynomial used. Any realization of that sign condition retains at least all the chosen circles with distinct centers and distinct contacts.

By Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., §13.1, Algorithm 13.2 and Theorem 13.11 (pp. 513–514), a realizable sign condition here has a simultaneous real algebraic sample. For this fixed number of parameters and fixed degrees, its real univariate representation has bounded degree and integer coefficient bit size O(log(n+1)). Coefficients in each univariate polynomial therefore have absolute value at most n^O(1) for n≥2. The real sample is t_j=g_j(θ)/g₀(θ) with g₀(θ)≠0 (the symbols g in this paragraph refer to polynomials in the univariate representation). All coordinates are in the same subfield K=Q(θ) of R of bounded degree; other embeddings of K can be complex.

Here are the denominator and size details. With f the integer defining polynomial of θ and a its leading coefficient, aθ is an algebraic integer, by the monic polynomial obtained from f. Every conjugate of θ is polynomially bounded by the Cauchy root bound for f. Choose h≥max_j deg g_j bounded and put b_j=a^h g_j(θ). These are algebraic integers with all conjugates polynomially bounded. The nonzero integer q=|N_{K/Q}(b₀)| is polynomially bounded, and q/b₀ is integral by the norm identity or the characteristic polynomial of multiplication by b₀. Hence the q t_j are integral with all conjugates polynomially bounded. For the bounded-degree coordinate polynomials, one common positive integer S=q^e, with e their maximum degree (or larger), makes all the coordinates of S x_i integral in O_K. All conjugates of these scaled coordinates and S itself are bounded by n^O(1). The resulting circles are of radius S in the distinguished real embedding. The unspecified constants throughout are uniform over all samples of the fixed format.

## 2. Count integral divisors and their bounded generators

Let L=K(i); the actual embedding K⊂R ensures [L:K]=2. Write bar for the automorphism fixing K and sending i to −i. Fix a bound d on [L:Q]. We use two elementary uniform estimates.

* For a nonzero integral ideal J of O_L of absolute norm N, the number of integral ideal divisors of J is at most τ(N)^d. Indeed the exponent of each prime above p is at most v_p(N) and there are at most d such primes. This applies to principal ideals without a class-number restriction. For N bounded by a fixed power of n, this count is O_{ε,d}(n^ε), with constants also depending on the fixed power, by the classical divisor bound.
* For an ideal, the number of its integral generators with all complex conjugates of absolute value ≤n^B is O_{d,B}((1+log n)^d). Their values cannot vanish. The product of all absolute values is a positive integer, hence each is at least n^{−B(d−1)}. The vector of logarithms of their absolute values lies in a box of side O_{d,B}(log n). For two generators in the same fixed small sub-box their quotient is a unit, all of whose conjugates have log absolute value at most the sub-box width in magnitude. There is a positive absolute logarithmic height gap for non-torsion algebraic units of degree ≤d, by Northcott finiteness and the height-zero characterization. Choose the width below that gap. Every quotient in one sub-box is then a root of unity, of which there are uniformly finitely many in degree ≤d. Counting the sub-boxes proves the claim. This avoids any regulator assumption and works also with nonreal embeddings of K.

For completeness the height gap can be obtained without a height theorem. Monic integer polynomials of degree ≤d with all roots of modulus ≤2 have finitely many coefficient possibilities by the elementary symmetric formulas. For a unit whose conjugates are all on the unit circle, all its powers belong to this same finite list of algebraic numbers, forcing it to be a root of unity. Among the finite remaining units of bounded degree with all conjugates in [1/2,2] in modulus, the maximum absolute logarithm of a conjugate has a positive minimum. This gives exactly the uniform grid width required above.

## 3. Two norm equations bound every possible chord displacement

Work in the scaled field model. Put a contact of any rich circle at the origin by translation and write w∈K² for the translated center. The rational center formula in §1 applies to any three contacts, since their coordinates lie in K. If (u,v) is a nonzero chord displacement to another contact, u,v∈O_K. Put m=u²+v²≠0 in the actual embedding and T=2 det((u,v),w). Then

    T² = m(4S²−m).

Indeed |w|²=S² and 2 (u,v)·w=m; subtract the squared dot product from m|w|². As T∈K and its square is integral, T∈O_K. Every conjugate of m and of T has absolute value at most n^O(1), the latter by its squared equation. No bound on the denominator of w is used.

The algebraic integer α=2S²−m+iT satisfies α bar(α)=4S⁴. Its principal ideal is therefore an ideal divisor of (4S⁴), whose absolute norm is at most n^O(1). The two estimates of §2 and the bounds on conjugates show that only n^o(1) distinct values of α can occur, uniformly with fixed format. Since m=2S²−(α+bar(α))/2, there are at most that many distinct m. The argument uses the automorphism over K, without assuming that it agrees with ordinary complex conjugation at every embedding of L.

For each fixed nonzero m, the integral element β=u+iv satisfies β bar(β)=m. The absolute norm of (m) in L is a positive integer bounded by n^O(1) because all conjugates of m are bounded and the degree is bounded. Again §2 gives only n^o(1) possibilities for β. The distinguished embedding recovers both real coordinates of the chord from β, so the total number of directed chord displacements arising from rich circles is n^o(1). Multiplying two subpolynomial bounds and the logarithmic factors preserves that conclusion.

Each pin has at most this many other sites on any rich circle through it. There are at most two circles of the specified radius per unordered pair and at least three unordered pairs per rich circle. Hence 3U≤n times the number of displacement vectors. The specialized configuration has at most O_ε(n^(1+ε)) rich circles. Section 1 preserved the selected count from the original real configuration, proving the assertion there as well.

## Scope and provenance

The parameter restriction is on the actual coordinates of all participating sites. Labelling an arbitrary abstract hypergraph by group elements does not provide it. If r exceptional sites are removed, the existing point-deletion inequality adds at most r(n−1) circles, so the little-o conclusion extends when all but o(n) sites belong to such a model of fixed format. Near-linear counting requires controlling that additive term as well.

Related earlier work by @Mpouralntinio, Left to Solve note 1015405 (2 December 2026, “INVERSE THEOREM, round 3”), considers specialization and local denominators in totally real fields. Bounded parameter count and one common integral scale across the coordinates supply the height control used here. This proof treats the other archimedean embeddings of a real embedded field directly. No independent historical novelty claim or unrestricted Erdős 104 solution is asserted.

Basu, Pollack and Roy, 2nd ed., §13.1, pp. 513–514: https://www.cs.umd.edu/~gasarch/COURSES/752/S26/slides/AlgorithmsInRealAlgGeom.pdf#page=519

Green and Ruzsa, Theorem 1.1: https://arxiv.org/abs/math/0505198

## Stronger conclusion for the original chord graph

The specialization also controls the set of displacement vectors in the **original** embedding. Include every rich triple in the sign system, which uses at most n³ witnesses, and include each nonzero squared norm |(x_i−x_j)−(x_k−x_l)|² distinguishing two originally unequal site displacements. This adds at most n⁴ bounded-degree polynomials of the same bit size. Each distinct original displacement occurring as a chord of a rich circle then survives as a distinct displacement on a rich circle of the specialized set. Applying the two norm equations shows that the total number of these oriented vectors in the original configuration is n^o(1), regardless of their original coordinates. This also bounds the number of permitted neighbors at every original pin. In particular even the total number of unordered labelled triples on circles of the specified radius is n^(1+o(1)) as an upper bound, by choosing the first vertex in n ways and its two neighbors in n^o(1) ways. This simultaneously allows many triangles on a single rich circle.

A related prior result is Currier and Solymosi, “Many unit distances requires many directions,” Corollary 2.10, https://arxiv.org/abs/2504.04208 . That corollary bounds the intersection size of one circle with a progression. The two norm equations here additionally bound the allowed displacements across all circles with at least three contacts.
