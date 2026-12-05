# A large-prime witness test for every fixed inverse-restriction slope

Let a≥1 be fixed, m odd, Q=2^m, K=GF(Q), L=GF(Q²) and d=aQ−(a+1). The permutation condition is gcd(2a+1,Q+1)=1, since d≡−1 modulo Q−1. Write f(x)=x^d on L with f(0)=0 and D(x)=f(x+1)+f(x).

Suppose at some odd prime P>a²+4a+2 there is a certified six-input fiber on the relative-trace-one output line over GF(2^P), with three different nonzero input relative traces. Then all odd m satisfying

    2^(m/2) ≥ (2a+3)^12+8

have a six-input fiber with non-real output. This is a sufficient test. It does not assert the existence of the degree-P witness for any unspecified a.

The direct input-pair cover gives the preliminary bound 2(a+1)², and the trace resultant below gives the sharper a²+4a+2 bound used in the statement. The same argument works for a prime P exceeding any independently proved bound on the prime factors of the normal generic coordinate extension. Without distinct input traces one can still use any binary-coordinate hyperplanes separating the three known pairs and avoiding 0,1. This does not change the conclusion for sufficiently large m, with the exact number of deleted hyperplanes adjusted as below.

## A fixed binary model and the exact critical locus

Choose ω²+ω+1=0, so L=K[ω] at every odd m, and write u=A+Tω and v=A+T(ω+1). For actual points v=u^Q and u+v=T. For geometric arguments over the algebraic closure this is an invertible linear change of two independent coordinates, with the conjugation swapping u,v. Work first on the open surface U with both coordinates outside 0,1. In particular all denominators are specified. Put

    H(u,v)=v^a/u^(a+1)+(v+1)^a/(u+1)^(a+1).

The two split output coordinates are H(u,v), H(v,u). They represent an everywhere regular map on U. On honest finite-field points this is exactly the normalized differential away from 0,1.

Let A₀=2 floor(a/2). One partial derivative of H vanishes identically. For a even the nonzero partial is with respect to u, and for a odd it is with respect to v. In either case that partial is

    J(u,v)=v^A₀/u^(A₀+2)+(v+1)^A₀/(u+1)^(A₀+2).

Thus the Jacobian is diagonal or antidiagonal and is nonsingular wherever J(u,v)J(v,u)≠0. Neither factor is identically zero, as is seen after treating u and v independently (at A₀=0 the sum of the two unequal powers of u is also nonzero). Thus the derivative map is dominant and generically separable of relative dimension zero.

At an actual finite-field point let h=u/(u+1). The equation J(u,v)=0 is equivalent to

    h^(A₀(Q−1)−2)=1.

The signed exponent is coprime to Q−1 since Q−1 is odd. Because h has order dividing (Q−1)(Q+1) with coprime factors, h has order dividing Q+1, so h^Q=h⁻¹. Substitution then gives u+u^Q=1. A trace-one input has D(u) in K, since conjugation swaps the input pair. This proves that *every non-real finite-field derivative fiber avoids the critical locus*, for all a. It also avoids u=0,1 since both have output one. In particular, no extra smoothness hypothesis on an actual non-real witness is needed.

## Generic finiteness and the prime-divisor bound

The target line Tr(b)=1 is given over the binary coordinate model by b=r+ω and its swap c=r+ω+1. Its preimage on U is cut out by H(u,v)+H(v,u)=1, a nonzero rational equation by dominance. Therefore its geometric components have dimension at most one. For general r on that line there are only finitely many input points: any components mapping constantly to r account only for finitely many exceptional outputs. The existence of the specified étale witness below ensures the chosen arithmetic component actually dominates this line.

Over the field GF(4)(r) clear the denominators of the two equations H(u,v)=r+ω and H(v,u)=r+ω+1. The first becomes

    v^a(u+1)^(a+1)+(v+1)^a u^(a+1)+(r+ω)(u(u+1))^(a+1)=0.

The second is obtained by swapping u,v and toggling the constant ω. Each has total degree 2(a+1) in u,v. The number of isolated geometric generic input points on U is bounded by [2(a+1)]² by affine Bézout. No extra open-surface roots are introduced since the four factors inverted on U are its only denominators. Even if the cleared equations have other components on the pole locus, affine Bézout still bounds the sum of degrees of their isolated components. Simultaneous translation (u,v)↦(u+1,v+1) pairs the open solutions without fixed points, so the number of generic unordered pairs is at most M=2(a+1)².

An unordered pair has coordinates T=u+v and Z=u²+u: these are invariant and determine u,v up to the simultaneous translation. The absolute Galois group over GF(4)(r) permutes at most M such geometric pairs. After adjoining all generic pair coordinates to the perfect closure of this field, the splitting group embeds in the permutation group on those pairs. Lifting each pair requires at most the separable quadratic equation u²+u=Z. Consequently all prime factors in the normal closure of the generic coordinate fields are at most max(M,2); purely inseparable base change creates no finite-field constants. The initial extension of constants to GF(4) adds only the prime two. The same bound applies to the finite field of constants of any dominant component in the curve of ordered triples of input representatives.

## One point forces a binary component

Use three copies of the cleared derivative equations with independent coordinates (A_i,T_i) and common r. Taking coefficients of 1 and ω over the binary ground field gives six equations of total degree at most B=2a+3 in affine seven-space. At the stipulated degree-P witness the six-by-six Jacobian in the six input coordinates is invertible, because each of its three blocks is the nonsingular derivative Jacobian computed above times nonzero denominator and basis factors. Thus the point is smooth of dimension one. Its regular local ring is a domain and a discrete valuation ring. A unique irreducible arithmetic component contains it, and its function field contains r as a transcendental variable because the map to the line is étale there.

The constant field of that component embeds in the residue field of its smooth point: finite constants are integral over the base field, hence lie in the integrally closed local ring and embed under reduction. The residue degree divides P. The preceding splitting-degree test excludes P from the possible prime factors of the constant field degree, so the constant field is precisely GF(2). Over this perfect ground field the component is geometrically integral. [Local domain criterion](https://stacks.math.columbia.edu/tag/00NP) and [geometric irreducibility criterion](https://stacks.math.columbia.edu/tag/037P).

The component has projective degree δ≤B^6 by affine Bézout. Its normalized genus is at most (δ−1)(δ−2)/2 by generic birational plane projection. Delete the infinity hyperplane, T_i=0 for i=1,2,3 and T_i=T_j for the three pairs, none of which contains this component. Their pullbacks remove at most 7δ points of the normalization. At odd m the resulting actual-field points have no poles and give three disjoint unordered input pairs, each with output r+ω. Hasse–Weil gives at least Q+1−(δ−1)(δ−2)√Q before deletions, which exceeds 7δ if √Q≥B^12+8. Small odd m must be addressed separately. For m divisible by an odd subdegree s with odd quotient, d restricts to the same formula at s, so one certified witness suffices for all such multiples. [Affine Bézout inequality, Theorem 2](https://citeseerx.ist.psu.edu/document?doi=f3015ae0cbf3e6fbc22f9bdb9c10639a8a02055f&repid=rep1&type=pdf) and [Hasse–Weil, Stichtenoth, §5.2](https://doi.org/10.1007/978-3-540-76878-4).

For three distinct pairs with repeated traces, for each of the six unwanted identifications x_i=x_j or x_i=x_j+1 choose one of their binary-coordinate affine linear equations failing at the witness. For each i also choose one linear condition excluding the pole 0 and one for the pole 1. Deleting all of the chosen hyperplanes and infinity costs at most 13δ. At a non-real witness T_i≠0 for all i because a base-field input gives real output, so the three pole exclusions can actually use only the three T_i=0 hyperplanes; this reduces the total to at most 10δ. In this variant the displayed large-field threshold still suffices: the exact Hasse–Weil difference at √Q≥δ²+8 is at least (3δ+6)√Q+1>13δ for δ≥1.

## Uniform formula for searching the trace of each input

With T=u+v, z=u²+u≠0, w=1/z, let E_j(w)=u^(-j)+(u+1)^(-j). The symmetric recurrence is

    E_0=0,  E_1=w,   E_j=w(E_(j−1)+E_(j−2)).

This follows since u⁻¹ and (u+1)⁻¹ have sum and product both equal to w. Write i≼a when every set bit of i is also a set bit of a. Binomial expansion in characteristic two gives

    F_a(T,w)=Σ_(i≼a) T^i E_(i+1)(w),    b=F_a(T,w).

The switched coordinate has the same T and w' = w/(1+(T²+T)w), so its equation is c=F_a(T,w'). The only extra excluded denominator here is 1+(T²+T)w=0, equivalent to the conjugate pole v=0 or 1. This reduction uses one polynomial of degree a+1 in w, and its conjugate. It recovers the slope-five degree-three formula as a=2. A trace resultant can be formed after clearing exactly the indicated w'-denominator to the power a+1; factors at poles or degree drops must be checked before interpreting individual resultant roots as actual inputs.

## Exact degree of the trace resultant

Over the function field GF(4)(r) put b=r+ω, c=b+1, h=a+1 and P=T²+T. Clear the original z-poles to obtain

    f(T,z)=b z^h+Σ_(i≼a) T^i z^h E_(i+1)(1/z),
    g(T,z)=c (z+P)^h+Σ_(i≼a) T^i (z+P)^h E_(i+1)(1/(z+P)).

Both are polynomials of degree h in z with leading coefficients b,c. Their z-resultant is not identically zero. At T=1 their difference is z^h, whereas f(1,0)=1 from the top term i=a and the monic polynomial E_h. At infinity in z their leading coefficients are nonzero.

The degree in T of this raw resultant is exactly 2h². From either the elementary-symmetric recurrence for E_j or induction on j, every occurring exponent l in E_j satisfies j/2≤l≤j; the highest exponent is j with coefficient one. Upon putting z=T²Z, every summand T^i z^(h−l) in the nondenominator part has T-degree at most 2h−1, since 2l≥i+1. The top forms after division by T^(2h) are bZ^h and c(Z+1)^h. Their resultant is nonzero. Thus the T-degree of the z-to-Z substituted resultant is 4h², whereas scaling the root variable by T² contributes the factor T^(2h²). Subtracting gives 2h².

At T=0 the resultant vanishes to exactly a². Work over the power series ring k[[T]] for k=GF(4)(r). The two reduced polynomials are z^a(bz+1), z^a(cz+1). Hensel lifting separates a single simple unit root of each polynomial, with residues b⁻¹ and c⁻¹, which are distinct. Factor these roots off, leaving monic small-root factors F,G of degree a. Upon substituting z=TZ and dividing the full polynomial by T^a, the reductions are (Z+1)^a and Z^a. Indeed the minimal possible T-degree in a summand is a+1+i−l≥a. Equality requires the leading monomial l=i+1 of E_(i+1). The first reduced sum is Σ_(i≼a) Z^(a−i)=(Z+1)^a, and for the second z+P=T(Z+1+T) translates this sum. The unit-root factors b(TZ−u_f), c(TZ−u_g) have reduction one; they are units as series in T with polynomial Z coefficients. It follows that T^(-a)F(TZ) and T^(-a)G(TZ) have integral coefficients and the respective reductions (Z+1)^a and Z^a. These have coprime reductions, so the resultant of the normalized factors is a unit. The root-variable and coefficient scalings give v_T(Res_z(F,G))=a²; all resultants involving at least one of the separate unit-root factors have valuation zero. This proves the exact vanishing order.

Discard the factor T^(a²), which accounts for the pole degeneration at T=0. The nonzero trace polynomial has degree

    N_a=2(a+1)²−a²=a²+4a+2.

No generic non-real point with T≠0 is lost. T is now a root of a degree-N_a polynomial, z has degree at most a+1 once T is chosen, and A is lifted by a quadratic. Consequently every prime factor of the normal generic coordinate extension is at most N_a. This proves the sharper witness-prime criterion in the theorem. The reduced resultant has coefficients in GF(2)[r²+r+1] if b=r+ω: replacing b by b+1 and z by z+P interchanges the polynomials, so each coefficient is invariant under b↦b+1 and therefore belongs to GF(2)[b²+b]. Cases a=1,…,6 in resultants.jsonl were reproduced from these equations by symbolic elimination over GF(2).

## Why this does not reach arbitrary slopes at prime half-degree

For any fixed odd prime m=p, normalize the base residue of a unit power to −1. Write the torus residue modulo Q+1 up to change of sign, induced by the Q-Frobenius rotation. Exactly one member s of {r,−r} has an odd representative in 1,…,Q, so s=2a+1 with 0≤a≤Q/2−1. For a given p, φ(Q+1)/2 Frobenius orbits have base inverse up to rotation. The effective geometric range √Q≥(2a+3)^12+8 requires 2a+3<Q^(1/24). It addresses at most O(Q^(1/24)) of those orbits even if every required finite certificate can be supplied; allowing compositional inverse increases this count by at most a factor two. Since Q+1 is odd and φ(ℓ^e)≥√(ℓ^e) for every odd prime power, φ(Q+1)≥√(Q+1). The proportion reached by this sufficient uniform bound therefore tends to zero.

The known real-output barrier is especially visible for torus slopes r=2^j, 1≤j<p. Their normalized odd slope is s=Q+1−2^j, so a=(Q−2^j)/2≥Q/4. The reciprocal slope likewise has normalized odd representative Q+1−2^(p−j). For all these classes both transformations leave the parameter beyond this proven geometric range. They also have at most four inputs at every real output, and both their forward and inverse binary weights are at least p−1. These properties leave the uniform classification problem open even after any finite collection of fixed-slope applications.

A different normalization sometimes helps in the torus-Frobenius classes. Rotating the output by a square changes the normalized base exponent to −2. Up to the relative-conjugation swap, the map can then be written u^(2^j−1)/v^(2^j+1), or (u/v)^(2^j)/(uv). This has bounded rational degrees when j is fixed. When both j and p−j grow it still has growing degree. The failure of the fixed-a sufficient bound should therefore be stated for the specific normalization used here.
