# Exact collision criteria for unions of multiplicative cosets

Work in F_q³ with characteristic p>3. Write γ(a)=(a,a²,a³) and w_k=(0,0,3k). Let H≤F_q* have index m, write Q=F_q*/H and [a] for the class of a, and choose a nonempty set J⊆Q. Let S={a∈F_q*: [a]∈J}. Suppose K⊆F_q is B₃, allowing repeated terms, and let W={w_k:k∈K}.

**Theorem.** For all sufficiently large q with m=o(q^{1/6}), the union W∪γ(S) is B₃ if and only if both conditions below hold. Equivalently there is a universal c>0 for which the result holds whenever m≤c q^{1/6} and q is sufficiently large.

1. For every nonzero t∈K∪(K+K), one has [t]∉J³, the threefold product in the cyclic quotient Q.
2. For every nonzero t∈K+K+K, the polynomial X³−t does not split with all three roots in S.

The bounds are independent of K,J and the characteristic. In particular, in this class of parameter sets any nonzero old vertical point precludes retaining more than half the nonzero moment curve. Exactly half is attainable over arbitrarily large fields. The preceding [unshifted construction](UnshiftedMomentCosets.md) gives a sufficient character condition in all orders. Here necessity in the cubic case uses actual mixed representations.

## Reduction by the number of old sites

Two sides with at most two fresh parameters each have equal first and second moments. Pad each to length two by zero parameters. Newton's identities then identify their unordered pairs, and all original fresh parameters are nonzero. After cancelling them, the equal-sized old multisets agree by the B₃ assumption (pad by an old point if needed). All-three-fresh uniqueness follows from the first three Newton identities. It remains to compare three fresh parameters a,e,f against j old points and 3−j fresh parameters, for j=1,2,3.

Put t equal to the sum of the j old scalars, and pad the other side's fresh parameters by j zeros. The two elementary symmetric functions of orders one and two agree. Newton's third identity shows aef=t. Thus t must be nonzero with [t]∈J³. When j=3, the positive triple has first and second elementary symmetric functions zero, hence is exactly the multiset of roots of X³−t. This proves the third-site test and the sufficiency of the two conditions.

## One old site and a genus-one character count

Fix t≠0 and a positive a∈F_q*. Write f=t/(ae) and order the two negative parameters b,c. They are the two roots specified by

    b+c=a+e+t/(ae),      bc=ae+t/e+t/a.

These identities give w_t+γ(b)+γ(c)=γ(a)+γ(e)+γ(f). For all but O(1) choices of a the smooth projective curve X_a of ordered roots is geometrically connected of genus one. It is the quadratic cover in e of the [positive pair discriminant](MomentCurveQuarterDeletion.md) at U=0,V=−t. After its denominator is squared away, that discriminant has four distinct finite roots for a≠0 and a³≠16t. The rational functions e,b,c on X_a satisfy the following stronger independence property: for every m prime to p, the cover obtained by taking mth roots of all three functions, after multiplying by arbitrary nonzero constants, is geometrically connected of degree m³.

To see this, the zeros of bc are the two roots of a²e²+te+at=0. They are distinct and nonzero if t≠4a³. No such zero has b+c=0 unless a³=t: simultaneous vanishing would give the positive cubic X³−t. Thus at a place over either zero, one of b,c has a simple zero and the other is a unit, while e is a unit. The two orderings afford such a place for each of b and c. At e=0 the quadratic cover is unramified. Indeed after multiplying the quadratic root equation by (ae)² and setting B=ae b, its specialization in B is B(B−t)=0. Thus e has a simple zero. If e^i b^j c^l is an mth power over the algebraic closure, the b- and c-valuations force m|j,l and the e-valuation then forces m|i. Kummer theory gives the asserted degree and connectivity. All exceptions in a are contained in a=0 or a³∈{16t,t/4,t}.

Consequently, for any three prescribed cosets of H, the number of points of X_a having e,b,c in the respective classes and giving five distinct finite nonzero sites is

    q/m³ + O(√q),

with an absolute implied constant even when m grows. Use the cover t₁^m=e/e₀, t₂^m=b/b₀, t₃^m=c/c₀ with representatives of the prescribed classes. Every soluble fibre away from its branch points has exactly m³ rational points. The branch coordinates are contained among the zero and pole divisors of e,b,c, a bounded number of geometric places: b,c are integral away from e=0,∞ and their zeros were described explicitly. The tame Riemann–Hurwitz formula bounds the genus by O(m³). The [Hasse–Weil estimate](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf) therefore gives the stated absolute error after dividing by m³. Repeated positive sites remove O(1) base places, as do repeated negative sites. A positive site never equals a negative one, since (X−a)(X−e)(X−f)=X(X−b)(X−c)−t.

Choose any A,E,F∈J with AEF=[t]. For a generic a in A, take e in E and b,c in any two classes in J. The first-moment construction forces f into F. The count is positive for m=o(q^{1/6}), so there is a five-distinct-site obstruction whenever [t]∈J³.

## Two old sites and a rational parameter

Fix any nonzero t which is a sum of two old scalars. An obstruction has positive parameters a,e,f with ae+af+ef=0 and aef=t. The sole negative parameter is b=a+e+f. Set z=e/a. Then

    a³=−t(1+z)/z²,    e=az,    f=−az/(1+z),
    b=a(1+z+z²)/(1+z).

Conversely every such nonzero solution gives the required equality of three moment coordinates. Given A,E,F,B∈J with AEF=[t], prescribe the classes of z,1+z and 1+z+z² in Q respectively as E/A, −E/F (with the sign interpreted as multiplication by [−1]), and (B/A)(−E/F).

To take a cube root in the required coset A, pass to Q'=F_q*/H³, whose order d is at most 3m. If a₀ represents A then its cube has a well-defined class A₃ in Q'. Choose any lift Z∈Q' of E/A. Prescribe

    [1+z]'=A₃ Z²/[−t]'

in Q'. This has the desired image in Q because AEF=[t]. Choose any lift of the prescribed class of 1+z+z². The polynomials z,1+z,1+z+z² have disjoint simple zero sets over the algebraic closure (p>3). Taking dth roots of the three polynomials with the appropriate coset twists therefore gives a geometrically connected Kummer cover of degree d³. Its geometric branch locus on the z-line has size at most five, including infinity. Riemann–Hurwitz and Hasse–Weil, exactly as above, give q/d³+O(√q) possible z, with absolute error. Omit any O(1) exceptional values, including zeros of the three polynomials and coincidences among a,e,f (given by z=1, z=−2 or z=−1/2). Since −t(1+z)/z² belongs to a₀³H³ there is an actual cube root a∈a₀H. The formulas put e,f,b in their prescribed classes. Any equality of b with a positive site would give t=0 by the two old zero parameters in the elementary symmetric identities. This gives a two-old obstruction whenever [t]∈J³ for m=o(q^{1/6}).

## Half of the parameters

If |J|>|Q|/2, then JJ=Q by pigeonhole, so J³=Q as well. A nonzero old scalar k then already produces a one-old obstruction. Conversely, in any square-order odd field of characteristic greater than three, choose H to be the squares, J the identity class, and K={k} with k a nonsquare. The prime-field elements 1,2,3 are squares in this field. None of k,2k,3k can equal a product of three members of S. Therefore W∪γ(S) is B₃ and |S|=(q−1)/2. This sharp example uses no asymptotic counting.

The [finite-field checker](vertical_moment_coset_criterion.js) enumerates actual moments and independently reconstructs all two-old signatures from the rational parameter. Across the [27 recorded field/index/scalar choices](receipts/vertical-moment-coset-criterion.json), every one-old compatible signature occurs, while fourteen configurations already realize every two-old signature. The smaller fields illustrate the need for a field-size condition.
