# Integer threading through projective lines of unbounded ambient degree

Let S be an infinite set of nonnegative integers. Suppose each finite prefix is covered, injectively within each assigned colour, by a bounded number of logarithmic line charts. A chart may be an affine line in ℱ_(q^h) with h≥2, or a projective line in ℱ_(q^h)^×/ℱ_q^× with h≥3. In the projective case the points are the nonzero elements of a two-dimensional ℱ_q-subspace modulo scalars. In the affine case take a line not containing the zero vector, equivalently a nonscalar line after the usual unit normalization through 1. Use a generator of the corresponding full cyclic group and allow arbitrary output multipliers and translations. Field sizes, characteristics, line direction, chart kind and extension degree may all vary between colours and prefixes; there is no upper bound on the ambient degree.

This holds exactly for those S contained in a finite union of finite sets and rational Frobenius rays

    {(c+m p^j)/d : j≥0} ∩ ℤ_≥0,

with p prime, c an integer, m,d positive integers, and p∤d. Moreover every fixed admissible degree h can be prescribed for all charts in the converse, either all projective or all affine. In particular one may prescribe quartic projective lines, which are modular B₃ constructions. With just one unit-affine colour, S lies in one ray plus its possible rational centre. As a result, a finite cover of this kind cannot represent the prefixes of an integer set whose counting function grows polynomially. This is a necessary condition on this construction family, not on all integer B₃ sets.

## The projective reduction

First use one colour and a unit exponent multiplier. Normalize the least exponent to 0 and fix a second exponent r>0. Absorb the multiplier into the generator and absorb the exponent translation into the line. Write θ for a full projective generator at one stage. Its degree over ℱ_q is h, since its projective order N=1+q+⋯+q^(h−1) exceeds every projective order in a proper subfield. Since the assigned r and 0 are distinct projective points, every assigned exponent a has

    θ^a=A_a + B_a θ^r,     A_a,B_a∈ℱ_q.

Applying three embeddings at θ,θ^q,θ^(q²), subtracting and clearing denominators gives

    (Y^a−1)(X^r−1) = (X^a−1)(Y^r−1),
    X=θ^(q−1),    Y=θ^(q²−1).

Here X has order N, because exponentiation by q−1 injects the full projective group into the multiplicative group. The order of Y=X^(q+1) is at least N/(q+1), and the order of Y/X=X^q is N. A projective line has q+1 points, so injectivity on growing prefixes forces q→∞. All three orders therefore diverge, uniformly in h≥3. No division by an unverified coordinate is required in deriving the cleared equality.

For an affine line with h≥2 the first two embeddings give the same equation for X=θ, Y=θ^q, with θ a primitive multiplicative generator. The orders of X,Y are q^h−1 and that of Y/X is N. If the chart kinds vary, pass to one kind on a cofinal subsequence.

Diagonalizing the polynomial identities as in [SingleFrobeniusOrbit.md](SingleFrobeniusOrbit.md) now gives a single field and nontorsion X,Y,Y/X satisfying all the displayed equations. That proof needs precisely these three nontorsion hypotheses after passage to the limit. In characteristic zero, Skolem–Mahler–Lech excludes infinitely many solutions of the resulting nondegenerate three-term exponential equation. In positive characteristic the residue descent in the one-variable function field gives a rational centre c/d and one possible prime-to-p part of da−c. Thus every noncentral a lies in one rational Frobenius ray.

For a nonunit output multiplier u, its gcd δ with the current period divides every difference of assigned positions. On an infinite stabilized colour the gcd eventually divides a fixed positive number. Stabilize δ, divide the differences by it, invert u/δ modulo the reduced period, lift the inverse to a unit at the original period, and split into the at most δ possible phases. This is the elementary congruence argument in [BoseChowlaIntegerThreading.md](BoseChowlaIntegerThreading.md) and works in either cyclic group. A diagonal stabilization of the bounded colour assignments reduces to finitely many such unit cases.

There is also a direct degree restriction for any fixed three assigned exponents in a unit chart. If a<b<c, dividing by θ^a makes θ^(c−a) a linear combination of 1,θ^(b−a). Therefore h≤c−a in the projective case, and the same bound holds in the affine case after expanding the affine relation. In particular no fixed infinite unit-colour branch can use arbitrarily large h after three anchors have stabilized. The recurrence proof above gives the single-ray conclusion even though the degree was initially unrestricted.

## Realization at a prescribed degree

Fix a ray and a desired h. Choose E divisible by h such that d(p^h−1) divides p^E−1, and put P=p^E. This is possible because p is coprime to d(p^h−1). Partition the Frobenius exponents into their classes modulo E. One nonempty integral class has entries

    a_j=(c+m p^r P^j)/d.

Let q=p^s tend to infinity with s≡1 modulo E, and let M be q^h−1 for the affine construction or (q^h−1)/(q−1) for the projective construction. We have gcd(P−1,M) dividing p^h−1 since gcd(E,hs)=h. Thus there exists w with

    (P−1)w ≡ (P−1)c/d (mod M).

For n=a₀−w and g=gcd(n,M), the integer g divides the fixed nonzero value (P−1)m p^r/d. In the cyclic group of order M, a primitive generator has n-th power of order M/g. Conversely every element of order M/g is such an n-th power of a primitive generator, by lifting a unit modulo M/g to one modulo M.

Choose e in the *fixed constant field* ℱ_(p^h) of degree h over ℱ_p. Since gcd(s,h)=1, it still has degree h over ℱ_q in ℱ_(q^h). Since h divides E, e^P=e. The affine line 1+eℱ_q consists of q distinct nonzero elements. In the projective construction their projective classes are distinct because e is nonscalar. They constitute an affine part of the projective line spanned by 1,e.

For each nontrivial character of the relevant cyclic group, its sum over these q elements has modulus at most (h−1)√q by Katz's affine-line estimate. In the projective case pull the character back to the multiplicative group. To count elements of order t=M/g on the line, express the order-t indicator as Σ_(v|t) μ(v) 1_[order divides t/v]. The latter subgroup has index gv, and its indicator is a normalized character average. Hence the count is

    q φ(t)/M + O_h(2^ω(t) √q).

The main term is ≥q/(g·2^ω(t)). With h fixed, M≤q^h, g bounded, and 4^ω(t)=q^o(1), so a line element represented by 1+y of order M/g exists. Take a primitive generator x with x^n=1+y, or the corresponding identity of projective classes. Write y=eb with b∈ℱ_q. For every j the exponent recursion gives

    x^(a_j−w) = (1+y)^(P^j) = 1+e b^(P^j),

again interpreted projectively when appropriate. Thus the whole class is carried by one chart. The increasing periods make each finite assigned prefix injective. Finitely many classes, rays and isolated points finish the converse.

The character-sum input is N. Katz, [An Estimate for Character Sums, Theorem 1](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf). The characteristic-zero recurrence input is summarized in H. Derksen, [A Skolem–Mahler–Lech theorem in positive characteristic and finite automata](https://doi.org/10.1007/s00222-006-0031-0).
