# Positive rational exponents with odd numerator and denominator at most 31

Let n=2m and q=2^m. Fix coprime odd integers 1<a<b≤31 with gcd(ab,3)=1, and suppose that a and b are units modulo q²−1. Put d=a/b modulo q²−1 and K=a(b−1)/2. For all 44 such pairs, the power permutation on GF(q²) has a direction-one differential fibre with at least six inputs whenever

    q ≥ [2(1+(K−1)²(2K−5))+12]².

The same exclusion holds for b/a and after Frobenius rotations. The condition on multiples of three is automatic for units in even dimension. The archived 44 results include values of v₂(b−a) for which the earlier valuation restriction allows four-uniformity. Combining the bound with the finite certificates below gives a classification for every even n ≥ 12. Exactly one admissible four-uniform permutation occurs among the 44 listed orientations: n=14 and a/b=5/17. Its exponent is 964=4·241 modulo 16,383, a rotation of the Kasami exponent with index four. The reciprocal and Frobenius equivalents follow from their invariance. This is an ordinary mathematical proof with independently replayed finite certificates.

## A rational function for unordered input pairs

Use the binary polynomial H_j defined by wʲ+w⁻ʲ=t H_j(t)² with t=w+w⁻¹. The Dickson recurrence gives H_j for odd j. For each nonzero finite t in GF(q), take either root w of w²+tw+1=0 in GF(q²). The roots are distinct, reciprocal and nonzero. Put x=1/(1+wᵇ); the other root gives x+1. The unit condition on b ensures the denominator never vanishes for t≠0 and that distinct t produce disjoint input pairs. With y=xᵈ+(x+1)ᵈ one obtains

    yᵇ = R(t) = t^((b−a)/2) H_a(t)ᵇ / H_b(t)ᵃ.

Indeed x+1=wᵇ/(1+wᵇ). Hence yᵇ=(1+wᵃ)ᵇ/(1+wᵇ)ᵃ, and squaring plus the identity defining H_j gives the formula. Distinct finite t with a common R-value give identical y because powering by b permutes GF(q²). The rational function has degree K. Its numerator and denominator are coprime and it is separable. The derivative of the expression in w is nonzero since a<b are odd. This construction and the symbolic valuation obstruction appeared in W104's earlier positive-rational work under runs/negative-powers.

## Bounding constants by unramified specializations

Write R=N/D and E for the splitting field of N(T)−Y D(T) over GF(2)(Y). For monic irreducible h of degree e in GF(2)[Y], form the binary polynomial

    F_h(T) = Σ h_i N(T)^i D(T)^(e−i).

Every h used here has e≥2. Its roots avoid R(infinity)=1. The checks certify the full degree eK and squarefreeness of F_h, so the specializations are finite and unramified. If all its irreducible factor degrees have least common multiple l, the fibre at any chosen root of h splits completely over GF(2^l). Lifting simple roots at Y=y₀+u puts the entire generic splitting field inside GF(2^l)((u)). Its constant degree divides l. Taking the gcd over the listed full specializations gives the integer c in each row of range31.json.

The entry marked selected identifies factors of one F_h whose degrees have lcm S coprime to c. At a chosen conjugate y₀ of h the selected factors provide Σ i·number(i)/e distinct roots in GF(2^S). Frobenius acts transitively on the e conjugates and distributes every irreducible factor equally among them. Choose three distinct roots and lift them into GF(2^S)((u)). Their function field over GF(2)(Y) is a subfield of E, so its constant degree divides both c and S. It therefore has constant field exactly GF(2). The associated curve of ordered triples of sheets has a geometrically integral component defined over GF(2) with a generic triple of distinct coordinates. The smallest certified fibre count in the table is four, one higher than required.

## Effective count on the curve of triples

Write L=K−1 and X=(P¹)³. The residual binary equation R(t₁)=R(t₂) after dividing by the diagonal is bihomogeneous of bidegree (L,L). Intersect it with its analogue for indices 1 and 3. The divisors have classes A=(L,L,0) and B=(L,0,L). Each residual pair scheme is finite over the first coordinate since R gives a finite map of projective lines. The intersection is a proper complete intersection. All its one-dimensional components dominate the first factor. The generic fibre is étale by separability. Cohen–Macaulayness excludes embedded components, hence the complete intersection is reduced.

The Koszul resolution and the projective-line cohomology formula give H⁰(O_C)=k over the algebraic closure: H¹(O(−A))=H¹(O(−B))=H²(O(−A−B))=0. The curve is connected. By adjunction its arithmetic genus is 1+L²(2L−3), since A·B·(A+B+K_X)=L²(4L−6). The normalization sequence for a reduced connected curve bounds each component's geometric genus by this arithmetic genus.

The degree of each coordinate projection on the selected component is at most L², by intersection with the coordinate hyperplane. Exclude the zero and infinity positions in each coordinate and the three pairwise equalities. The resulting cost on the normalization is at most 12L². None of these divisors contains the selected component. Hasse–Weil gives at least q+1−2g√q rational points before exclusions. For √q≥2(1+L²(2L−3))+12 and K≥15, this exceeds 12L². A surviving triple gives six distinct inputs for the original power map.

## Verification

The search uses distinct-degree factorization. The independent verifier constructs H_j in the alternative variable X²+X using M_j(X)=Xʲ+(X+1)ʲ. It checks every stated multiplicity with gcd(F_h,T^(2^k)−T), full degree, squarefreeness, irreducibility of h and the coprimality of the two constant bounds. The complete exact ratio set is regenerated from the integer conditions.

    python3 verify-splitting.py range31.json

The polynomial-specialization method adapts the W104 selected-root construction in research commit 09ca3f7ac9b76b63a12df7757b089513cace22a3. Splitting-field approaches to differential uniformity in polynomial families also appear in Aubry, Herbaut and Voloch, Acta Arithmetica 188 (2019), [doi:10.4064/aa170806-11-7](https://doi.org/10.4064/aa170806-11-7). The rational pair parametrization and its symbolic subfamilies are documented in the W104 branch at e7461fb87f9b41857f82f29399d70155a6eb35ce. Hasse–Weil and the genus facts use the standard curve results in H. Stichtenoth, [Algebraic Function Fields and Codes](https://doi.org/10.1007/978-3-540-76878-4).

## Every smaller even dimension

There are 1,741 small cases below the individual thresholds. Exactly 684 give a numerator or denominator that is a nonunit. One is the n=14 Kasami case above. The remaining 1,056 have explicit differential fibres of size at least six. Of these, 1,044 are stored as three half-field parameters. The replay chooses a common quadratic tower, solves each Artin–Schreier equation by binary linear algebra, reconstructs six distinct elements x in that tower and directly checks their original powers with the full modular exponent. The other 12 already give six ambient points. The verifier regenerates the complete expected set from the inequalities and checks the exact classical list.

    python3 verify-finite.py range31.json ambient-witnesses.jsonl folded-31.txt.gz

The separate discovery files finite.cpp and field-poly.hpp use a Frobenius gcd in the half-field. They are unnecessary for verification. Field irreducibility, direct powers and standard-family enumeration are shared with the independently verified sibling packet at ../fixed-cores-finite/verify.py.
