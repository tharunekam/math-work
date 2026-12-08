# Fixed changes in either Fibonacci index fail almost everywhere

For a fixed integer B≥1, allow all index displacements (a,b) in the square |a|,|b|≤B other than (0,0). Define
```
D_(a,b)(i,j) = F_(i+a) − F_i + F_(j+b)² − F_j²,
r_(a,b) = m² − D_(a,b)(i,j).
```
For any given original representation n=m²+F_i+F_j², these are exactly the residuals n−F_(i+a)−F_(j+b)² at the translated indices. Only valid alternative indices are relevant.

**Theorem.** Let K be a fixed positive integer and let L(m) tend to infinity. For each ε>0, for a proportion tending to one of the prime roots m∈(X,2X], at least (1−ε)|S_m| original distinct offsets satisfy the following simultaneous property. For **every** given eligible index representation of such an offset and **every** allowed nonzero displacement (a,b), the residual r_(a,b) has at least K distinct prime divisors below m and at most L(m). In particular, any original H2 witness for such an input must change at least one of its two given indices by more than B. This holds even if the admissibility parity filter on the competing pair is discarded.

## The two-variable finite-field estimate

Use the split test primes and disjoint groups from ALL-NEAREST-SURVIVORS-ESCAPE-TO-INFINITY.md. In particular q≡−1 mod 60, z(q)>100√q, and in each fixed parity class α^i or α^j runs uniformly on a coset of H=⟨α²⟩, with |H|>50√q. Condition the two original indices independently modulo 6. We show that, over the two parity cosets, D_(a,b) is a nonzero square on at least one quarter of the pairs for every sufficiently large usable q. Remove a finite set of primes depending on the fixed displacements as necessary.

If a=0, this is the one-coordinate quartic estimate already proved. If b=0, a≠0, set x=α^i, eᵢ=(−1)^i, h=α^a, and λ=(−1)^a. Then
```
(α−β)x² (F_(i+a)−F_i) = (h−1)x³ − eᵢ(λh⁻¹−1)x.
```
The cubic has two distinct nonzero simple roots as well as the simple root 0, outside the finite primes where h=1 or h=λ. The scalar α−β can change a character sum only by a factor of absolute value one. For every twist by a multiplicative character, the two nonzero simple roots give the same distinct-root Weil argument as for the quartic. Thus the error in the coset sum is at most 3√q+1; the proportion of nonzero squares exceeds 1/3 at large q.

Now suppose ab≠0. Hold x=α^i fixed and let A=F_(i+a)−F_i. For y=α^j, s=α^b, η=(−1)^b and eⱼ=(−1)^j, the quartic in the independent y-coordinate is
```
5y²D_(a,b) = (s²−1)y⁴ + [2eⱼ(1−η)+5A]y² + (s⁻²−1).
```
The leading and constant coefficients are nonzero. The discriminant in y² vanishes for at most two values of A over the algebraic closure. For any fixed A the relation
```
(h−1)x² − (α−β)Ax − eᵢ(λh⁻¹−1) = 0
```
has at most two solutions x because h−1≠0. Hence in each i-parity coset at most four x give a nonsquarefree quartic. For every other x, the estimate for all multiplicative twists of the quadratic character of a squarefree quartic applies uniformly in its middle coefficient. At least one third of y in its parity coset give a nonzero square. The fraction of good x is at least 1−4/|H|, so at least one quarter of all pairs succeed for each large q.

## The original input count

At each of N independent prime groups take total reciprocal weight in [1,2]. Conditioned on the mod-6 classes of both i and j, the group variables are independent for a uniform pair of indices in their joint periods. This follows by applying the Chinese remainder theorem separately to each index, since the odd parts of q−1 are coprime between groups and coprime to 3. Each group contributes a weight in [0,2] of mean at least 1/4. Chebyshev gives total nonzero-square weight at least N/8 except on at most 256/N of the classes. On the remaining classes, the distinct available prime divisors under uniform unit root residues have mean at least N/4 and variance no greater than their mean. For N≥8K the probability of fewer than K is at most 16/N. The fixed-modulus prime number theorem and periodicity transfer both estimates to prime roots in (X,2X] and complete index rectangles of side lengths proportional to log X. Let X tend to infinity and then N tend to infinity.

The actual input region is a subset of such a rectangle and has order (log X)² per root, also when counted by distinct offsets. Sum the exceptional counts for the finitely many displacements. If even one given representation of an offset is exceptional, that offset is charged to an exceptional pair, so the conclusion holds simultaneously over its given representations. If an index near the lower endpoint makes some shifts undefined it may simply be omitted; those strips contain O_B(log X) pairs per root. For all valid bounded shifts F_(i+a)+F_(j+b)²=O_B(m), so r=m²+O_B(m) exceeds m for large roots. Every detected q is a proper divisor below m and L(m). Markov's inequality over prime roots proves the result.

A diagonal choice also lets the permitted index radius and the required number of factors tend to infinity sufficiently slowly, with exceptional root and input proportions both tending to zero. This is a necessity result for a successful original witness. Its proof does not supply the unrestricted witness.
