# Meromorphic relative-flex reduction and rational divisor-rank obstruction

2026-12-08 UTC, w57 generation 2. Written mathematics only; no Lean replay or independent review. Uses the selected contact-minimal triangle-free global optimizer and the exclusion of nontrivial additive phase splittings in CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md. Strengthens FINITE-SPECTRUM-AND-RATE-GAPS.md. It is an obstruction to a class of feasible motions, not a construction of a diameter-shortening motion.

## 1. Relative rotation functions and cycle classes

Identify the plane with C. Let B be a selected contact-minimal triangle-free global optimizer with D>=3 and connected active unit skeleton S containing every diameter endpoint, as in DIAMETER-COUNT.md. Consider a continuous feasible labeled motion z_x(u) on a real interval about (or one-sided at) u=0, with z_x(0)=x, separation >=1 and diameter <=D. Shrink the interval so that all initially inactive inequalities retain strict slack. Contact minimality then implies exact preservation of every initial unit and diameter row. For each oriented active edge e=(x,y) let d_e=y-x and f_e(u)=(z_y(u)-z_x(u))/d_e. This does not depend on orientation. It has modulus one and f_e(0)=1.

Fix one active edge e0 and put g_e=f_e/f_e0. All g_e have modulus one and g_e(0)=1, with g_e0=1. For any oriented closed walk C in the active graph,
    sum_{e in C} d_e g_e(u)=0,
with signs for reverse traversals. The common factor f_e0 cancels because it is nonzero. If the distinct functions g_e are linearly independent over C, each class of equal g_e has zero sum of original vectors on every closed walk. Integrate the original cochain restricted to each class along paths from a base vertex of S; the zero cycle sums ensure path independence. The resulting potentials sum to x up to a constant, and on an active edge precisely its own potential has the original nonzero increment. Thus these classes are an additive phase splitting. By the cyclic terminal obstruction and contact minimality, there can be only one nonempty class. Since g_e0=1 all g_e=1, and connectivity gives z_x(u)=b(u)+f_e0(u)x throughout this smaller interval, i.e. rigidity on S. Isolated slack sites are not constrained.

## 2. Entire relative motions and finite-divisor meromorphic motions

Suppose each relative factor g_e extends meromorphically to the whole complex plane, with only finitely many zeros and poles there (no growth bound at infinity). The extension agrees with the real motion on a nontrivial interval near zero. Let g_e^#(z)=conj(g_e(conj(z))). The identity theorem gives g_e g_e^#=1 meromorphically on C. In particular no zeros or poles lie on the real line; the order at a nonreal point a is the negative of the order at conj(a).

For each e there is a rational function r_e with the same finite divisor as g_e, |r_e(u)|=1 for real u and r_e(0)=1: take the finite product of ((z-a)/(z-conj(a)))^{m_e(a)} over the upper-half-plane representatives a of the pairs in the divisor, with m_e(a)=ord_a(g_e), and divide by its value at zero. Its quotient g_e/r_e is an entire nowhere-zero function, so on simply connected C it is exp(h_e) for an entire h_e with h_e(0)=0. To see existence of h_e, integrate its logarithmic derivative from zero, since this derivative is entire; the initial value fixes the multiplicative constant. For e0 take r_e0=1, h_e0=0.

Use the classical exponential-independence theorem of Borel in the case of constant coefficients, and its polynomial-coefficient extension due to R. Narasimhan: exponentials of finitely many entire functions whose pairwise differences are nonconstant are linearly independent over C[z]. They are then independent over C(z) by clearing denominators. Source: W. Dale Brownawell, "The Algebraic Independence of Certain Exponential Functions", Canadian Journal of Mathematics 28 (1976), 968–976, opening paragraph, https://doi.org/10.4153/CJM-1976-094-9 (article page https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/algebraic-independence-of-certain-exponential-functions/1250D3A9560C412092E1DD588C4B5FBF). Primary source: R. Narasimhan, theorem 1, https://doi.org/10.5802/aif.391. The theorem is an external classical complex-analysis input, not a Lean-verified result in this project.

Group edges by equality of h_e. Because all h_e(0)=0, distinct classes have nonconstant differences. For any oriented closed walk C the meromorphic identity
    sum_j exp(h_j(z)) [sum_{e in C of class j} d_e r_e(z)] = 0
holds by analytic continuation of the real closed-walk identity. Exponential independence over rational functions says each bracket vanishes identically. Evaluating at zero shows that each class of h has zero sum of original vectors on every closed walk. Integrating exactly as in Section 1 produces an additive phase splitting. The cyclic terminal obstruction forces only one class; since h_e0=0, every h_e=0. Hence every g_e is rational.

It follows that any such meromorphic finite-divisor flex, after rotating by the inverse of the common real unit factor f_e0 and translating a base vertex to its original position, is a rational parametrization on S. Indeed the relative vertex coordinates are path sums of the rational vectors d_e g_e. This does not assert that every local analytic flex has a meromorphic continuation, nor that an arbitrary rational flex is impossible.

If all relative g_e are entire, the reflection identity makes them nowhere zero; then all r_e=1 and rigidity follows. In particular a nonrigid feasible motion cannot have every normalized relative rotation function extend holomorphically to C. This permits arbitrary entire trajectories up to a common translation and rotation, not merely finite Fourier spectra. The obstruction is intrinsic to the ratios g_e; an irrelevant common rigid motion can have arbitrary singularities.

## 3. Rational rank-one divisor obstruction (independent elementary step)

Assume the relative g_e are rational. By the reflection identity each is a product of normalized factors ((z-a)/(z-conj(a))) as above; indeed the ratio of two rational functions with identical finite divisors is constant, and the value at zero fixes that constant. Let m_e be the integer vector of orders at the finitely many upper-half-plane representatives of zero/pole pairs of all g_e.

If these integer vectors have rational linear span of dimension zero, all g_e are one. If the span has dimension one, choose a primitive integer vector m spanning it. Every integer vector on that line is an integer multiple k_e m: the gcd of the primitive vector's coordinates is one, so a Bezout linear combination of them equals one, which gives integrality of k_e. Let R be the normalized rational product associated with m. Then g_e=R^{k_e}. The distinct Laurent powers of a nonconstant rational function are linearly independent over C: after clearing a common negative power, a nonzero polynomial cannot vanish on its infinite image. Section 1 now forces rigidity.

Thus any nonrigid rational flex must have divisor vectors of rank at least two. In particular it must use at least two distinct conjugate zero/pole pairs among its normalized relative edge rotations. More generally any proposed flex whose normalized factors lie in a cyclic multiplicative group of nonconstant functions is rigid whenever the generator has infinite image on the interval. No assumption of a common degree bound or common pole order is needed for the rank-one exclusion.

## 4. Rank two does not imply function independence

For A(z)=-(z-i)/(z+i) and B(z)=-(z-2i)/(z+2i), the four distinct rational functions 1,A,B,AB all have modulus one on the real axis and value one at zero. Their divisor vectors have rank two, but direct expansion over the common denominator (z+i)(z+2i) gives

    AB = 1 + 3A - 3B.

Thus a divisor-rank-two extension of the Laurent-power argument by function independence alone is false. This is a counterexample at the level of normalized functions only, not a feasible geometric flex or packing counterexample. Further cycle/geometry information is needed in rank two and higher.

## Scope

This strengthens finite-spectrum rigidity, identifies a rational residual class among meromorphic finite-divisor motions, and excludes rank-one rational flexes. It uses contact minimality and the previously written exterior-walk bound for a selected optimizer; it is not a theorem about rigidity of all original sites, and it does not assert the existence of a nontrivial flex. Local analytic motions can have branch points or essential singularities preventing this continuation. No original matching exclusion, exact triangle, Lean verification, or official root submission.
