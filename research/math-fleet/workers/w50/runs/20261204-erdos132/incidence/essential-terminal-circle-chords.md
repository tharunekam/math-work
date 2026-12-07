# An essential dyadic class forces almost n rare distances

Let n distinct Euclidean sites realize a nonempty class of squared distances x·4^k, k∈Z. Suppose every squared distance outside the class belongs to a real subfield F and x∉F. Write R for the number of distinct positive distances with unordered multiplicity at most n. Then for n≥79,

    R ≥ n − (5/2)√(1080 n) − 7/2.

In particular R≥n−O(√n). This conclusion also holds for all n with the displayed bound, as its right-hand side is negative for the smaller values. The bound (n−1)/6 in essential-terminal-linear-rarity.md remains stronger at moderate sizes.

## Why 79 sites suffice

The four-site dyadic obstruction excludes a marked K₄. An unmarked K₈ therefore exists for n≥R(4,8). Table Ib in Radziszowski's Small Ramsey Numbers, revision 18, reports the upper bound 79, crediting Angeltveit and McKay. The previous elementary recursion gives 120 without the external Ramsey computation. The common-reflection argument in essential-terminal-multiplicity.md applies without any other change. It puts the changed pairs between two nonempty off-axis parts, forming a star or a K₂,₂. At each marked level there are at most two pairs. This is the only use of the Ramsey input.

Reference: S. Radziszowski, Small Ramsey Numbers, Electronic Journal of Combinatorics, Dynamic Survey DS1, revision 18, 24 April 2026, §2.1, Table Ib, p. 7. https://doi.org/10.37236/21

## A bounded-chord count for points on a circle

Suppose a finite set of leaves on a circle of positive radius has normal coordinates c·4^k relative to some oriented line, where c is fixed and nonzero. Reflect or reverse the normal when needed and divide both plane coordinates by |c|. The normal coordinates are now 4^k, with at most two physical points at each coordinate.

A positive chord shorter than the diameter has central-angle cosine s with −1<s<1. Write h for the normal coordinate of the circle centre and r>0 for its radius. The two endpoint heights X,Y satisfy

    (X−h)² + (Y−h)² − 2s(X−h)(Y−h) = r²(1−s²).

This follows by expressing their centred unit radii in orthogonal coordinates and eliminating their horizontal components. Either orientation of the chord gives the same equation. Its left-hand quadratic part is positive definite, so its real zero locus after moving the right side to the left is bounded. Expanding gives at most six nonzero monomials supported among (0,0), (1,0), (0,1), (2,0), (1,1), (0,2).

For a solution (X,Y)=(4^i,4^j), order the magnitudes of the nonzero terms. The largest is at most five times the second largest because their signed sum is zero. For some unordered pair of distinct exponent vectors a,b this places (a−b)·(i,j) in an interval of length 2 log₄5<3. This interval contains at most three integers. There are at most 15 pairs of supports, so the integer solutions belong to at most 45 lines in the (i,j)-plane.

On any one such line with integer solutions, write (i,j)=(i₀,j₀)+t(u,v) for t∈Z and a primitive integer direction perpendicular to a−b. Put T=4^t. The restricted polynomial is Laurent in T with degree span at most four. To see this, differences of support vectors lie in the hexagon whose vertices are ±(2,0), ±(0,2), ±(2,−2). The absolute determinant of two vectors of this hexagon is at most four, as can be checked at the vertex pairs by bilinearity and convexity. Each degree difference on the line is this determinant divided by gcd(|a₁−b₁|,|a₂−b₂|)≥1. The Laurent polynomial is nonzero: otherwise the entire curve (4^i₀ T^u,4^j₀ T^v), T>0, would lie in a bounded ellipse. A nonconstant coordinate goes to infinity at one of T→0 and T→∞. After multiplying by a power of T we have an ordinary nonzero polynomial of degree at most four, with at most four distinct positive roots. There are at most 180 ordered height pairs in all.

Each ordered height pair admits at most four ordered pairs of actual leaves, and each unordered positive chord contributes two orientations. Thus each positive chord shorter than the diameter occurs at most 360 times among the leaves. For a diameter its heights satisfy X+Y=2h. A sum of two integer powers of four determines their unordered exponents uniquely: clear negative powers and use the usual base-four representation, where even equal exponents give the digit 2 without a carry. So the diameter also satisfies the bound. Consequently l leaves realize at least l(l−1)/720 distinct positive distances.

## Counting globally rare distances

In a reflection star let the centre be the single site on one off-axis side and let l be the number of sites on the other. Every leaf Y belongs to the same Apollonius circle |Y−P′|²=k|Y−P|² for the centre and its mirror, with k>0 and k≠1. This is a genuine circle since P≠P′. Its signed normal height relative to the common reflection line is (k−1)D/(4h_P) for the marked squared distance D from P to Y. Thus the preceding power-of-four height bound applies. The L marked labels are all rare, and L≥l/2.

The full configuration has fewer than n/2 frequent distances because each uses more than n unordered pairs out of n(n−1)/2. It follows that R>l(l−1)/720−n/2. If l≥1+√(1080 n), this gives R>n. Otherwise use the axis endpoint count from essential-terminal-linear-rarity.md. With e=l+1 off-axis points it gives R≥L+n−3e+2≥n−(5/2)l−1. Substitution gives the displayed estimate. For K₂,₂ we have e=4, L≥2, so the same axis argument gives R≥n−8 and hence the displayed weaker bound.

This is a conventional proof for a relatively irrational complete dyadic class. The arithmetic step counts solutions of a specific six-monomial equation and requires no general S-unit theorem. Kernel verification of the full asymptotic implication remains pending.
