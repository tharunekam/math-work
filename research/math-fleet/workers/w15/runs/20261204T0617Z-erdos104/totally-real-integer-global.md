# Rich unit circles over all totally real algebraic integers

Let R be the ring of all totally real algebraic integers in a fixed real algebraic closure. Write U(P) for the number of distinct unit circles containing at least three points of an n-point planar set P. If P is contained in a translate and orthogonal image of R², then

    U(P) = O(n + n^{1+6/sqrt(log n)}) = n^{1+o(1)} as an upper bound.

The implied constant is absolute. There is no condition on degree, height, discriminant, or the choice of number field. The proof uses only a finite classification of non-axis chords and the unit-distance theorem of Schwartz, Solymosi and de Zeeuw. An elementary weaker conclusion using the conventional unit-distance bound is U(P)=O(n^{4/3}).

## Algebraic restrictions on a rich chord

Apply the inverse isometry. Put all finitely many coordinates in one totally real number field K. The center c of any rich circle is in K², by solving the two nonsingular linear equations obtained from three distinct contacts. Every real embedding preserves the equation defining each of these contacts on the unit circle. For a chord (u,v), every conjugate of its integral coordinates belongs to [−2,2]. An algebraic integer x totally in this interval has the form x=ξ+ξ⁻¹ for a root of unity ξ. Indeed, any root of Z²−xZ+1 is an algebraic integer, and every conjugate has modulus one. Kronecker's theorem gives the claim.

Identify the plane with C. The ratio z=(p−c)/(q−c) of two radial vectors belongs to K(i). Write m=u²+v² for the squared chord. We have z+z⁻¹=2−m. It follows that z is an algebraic integer, through the same monic polynomial argument. Every embedding has |z|=1 since conjugation on K(i) commutes with every embedding into C. Thus z is a root of unity.

## Classification of non-axis chords

Use normalized absolute trace T, given by the sum of conjugates divided by degree. It is additive and independent of the common field in which it is evaluated. A primitive k-th root of unity has normalized trace μ(k)/φ(k), by the elementary Möbius inversion formula for primitive-root sums. For x=ξ+ξ⁻¹ we obtain

    T(x²) = 2 + 2μ(k)/φ(k),    k=ord(ξ²).

For x≠0, either x=±1 and T(x²)=1, or T(x²)≥3/2. To check the only possible exceptions, the orders with φ(k)<4 are 1,2,3,4,6. They give T(x²)=4,0,1,2,3 respectively. For k=3, ξ is a primitive third or sixth root and x=±1. Equality at 3/2 implies φ(k)=4 and μ(k)=−1, thus k=5; there are finitely many such x.

Suppose that u and v are both nonzero. If both are ±1, then m=2. Otherwise T(m)≥5/2, whereas T(m)=2−2μ(M)/φ(M) for M=ord(z). This forces μ(M)=−1 and φ(M)≤4, so M∈{2,3,5}. The squared length of every non-axis chord therefore belongs to

    {2, 3, 4, (5−√5)/2, (5+√5)/2}.

For every squared length in the list other than 4, the actual oriented non-axis chord belongs to a fixed finite set independent of K and P. For m=2 the trace forces both components to be ±1. For m=3 either one is ±1, fixing the other up to sign, or both have normalized square trace 3/2. For either quadratic value, T(m)=5/2, so one coordinate is ±1 and the other has square trace 3/2.

For m=4 write u=ξ+ξ⁻¹. Since v²=4−u²=−(ξ−ξ⁻¹)², (u+iv)/2 equals ξ or ξ⁻¹. Every possible diametral chord makes a rational multiple of π with the horizontal axis, including the axial diameters.

## Counting circles

Every noncollinear triple contains a pair joined by a non-axis chord: if two vertices of a triple share one coordinate, the third cannot share coordinates with both of them unless all three are collinear. Three distinct points of a circle are noncollinear. The finite oriented vector set from the non-diameter cases accounts for O(n) unordered pairs, as each vector and one endpoint determine the other. The diameter cases have length two and rational angle. Apply the Schwartz–Solymosi–de Zeeuw upper bound to the set P/2. There are at most n^{1+6/sqrt(log n)} such pairs. Since two distinct points determine at most two unit circles, summation gives the asserted estimate. Alternatively the five allowed radii and the ordinary planar O(n^{4/3}) unit-distance bound suffice. Each statement counts the centers of actual rich circles irrespective of their being input points.

There are at most 40 contacts on any rich circle, uniformly in its center. From a fixed contact there are at most two other axial contacts and one antipode. The remaining possible directed vectors number at most 36. With φ=(1+√5)/2 their absolute coordinate pairs, up to permutation, are (1,1), (1,√2), (φ,1/φ), (1,φ), (1,1/φ). Indeed the nonzero coordinates having normalized square trace exactly 3/2 have absolute value φ or 1/φ by the primitive fifth-root calculation. The possible signs and permutations of these five pairs give 4+8+8+8+8=36. Thus the same near-linear bound holds even for all labelled triples of contacts: each distinct circle contributes at most 40·39·38 ordered triples and each triple specifies its own center.

## Fixed degree and denominators

If [K:Q]=d is fixed, then U(P)=O_d(n). In any eligible chord coordinate x=ξ+ξ⁻¹, the degree of ξ is at most 2d. Since φ(k)≥sqrt(k/2), its order is at most 8d². There are O(d⁴) permissible values of x and O(d⁸) chord vectors. This gives the claimed linear bound directly.

For P contained in (1/D)O_K² with K totally real of fixed degree and D≤n^C, U(P)≤n^{1+o(1)} independently of individual coordinate heights. On rescaling the radius to D, the conjugates of each chord coordinate are bounded in absolute value by 2D, because the conjugated center and points lie on a real circle of radius D. Thus the number-field divisor and bounded-generator argument in bounded-degree-field-count-review.md applies, without needing height bounds on any point itself. Rational translations and rigid motions are unnecessary restrictions for this corollary because only differences and distances enter the result.

These results concern coordinates or differences integral over the totally real field after the stated normalization. For example, the three rational contacts (1,0), (−1,0), (3/5,4/5) are on a real unit circle. One pair has squared distance 4/5. Squared distances in R² are algebraic integers and every rational algebraic integer is an ordinary integer, so no rigid motion puts this configuration in R². There is no unrestricted reduction from the original problem in this argument.

## References

* Ryan Schwartz, József Solymosi and Frank de Zeeuw, “Rational distances with rational angles,” Mathematika 58 (2012), 409–418, Theorem 2.1, https://arxiv.org/abs/1008.3671.
* Kronecker's characterization of algebraic integers totally in [−2,2], for example https://simonscollab.icerm.brown.edu/wp-content/uploads/2021/01/linear.pdf, p. 8.
* Joel Spencer, Endre Szemerédi and William T. Trotter, “Unit distances in the Euclidean plane,” https://trotter.math.gatech.edu/papers/44.pdf.
