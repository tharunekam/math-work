# Independent review of the later LCM research results

This review concerns partial results for JSP-000550 / Erdős 677. It does not establish the unrestricted original statement and does not authorize a complete-solution submission.

## Separation of the two starts

I read `search2/experimental/SHIFTED_PROJECTION.md` and its full exact-arithmetic control program. Put δ=m−n, s=2k−1 and T=δ+k−1. Every maximal prime power in a hypothetical common LCM divides one of the positive integers δ−k+1,…,δ+k−1. For an interval of s terms its product/LCM is divisible by s!/lcm(1,…,s), as follows by summing the counts of multiples of each prime power. Thus the projection LCM is at most lcm(1,…,s)·binomial(T,s).

Combining this with L>m^k/(k−1)! gives exactly the displayed inequality for T/k. The comparison with the integral of log on [1,2] loses a factor 2 and gains a factor k; k≥2 is sufficient. Since k/(2k−1)>1/2 and the base exceeds one, the resulting square-root bound is strict. The previously reviewed all-length result m/k>24000 and the rational Taylor upper bound exp(1+2·1.03883)<22 imply T>66k, hence δ>65k+1. The singleton case has no collision. The former δ>9k result is consequently strengthened.

The independent control replay passed 9,433 arithmetic-progression defect checks and 2,508 support-cover/exponent checks. These finite controls accompany the general mathematical proof; they are not a substitute for it. The external prime estimates and the unrestricted finite certificate are the same dependencies reviewed in `PRIME_BOUND_REVIEW.md` and committed at e43fee34cbb03d047a1cc7ac3f4c3515b10a9ec9.

## Separation from a fixed rational slope

For coprime u≥2,v≥1, retaining later terms B not divisible by u guarantees every projected difference vB−uA is nonzero. Grouping B by residue modulo u places every difference in the asserted arithmetic progression of length k+v(t_r−1). The number S of overcovering terms satisfies S≤(u+v)t, including k<v. For primes not dividing u, the usual prime-power counting yields the prime-to-u portion of the factorial defect. The omitted factors are bounded by C_u^ell, with C_u=product over p|u of p^(1/(p−1)). This validates the displayed power lower bound for H. It does not imply a contradiction at an arbitrary irrational slope.

## Jacobian rank lower bounds

I read `general/JACOBIAN_RANK_LOWER.md` and all of `verify_jacobian_rank_lower.py`, then ran the independent standard-library verifier. It confirmed rank lower bounds 3,3,4,5,5,4,4 at the seven listed ratios.

Irreducible sextic reduction proves transitivity on six branch roots. Each nonzero geometric 2-torsion class is represented uniquely by an unordered pair of distinct roots; transitivity rules out a rational such class. Rational torsion therefore has odd order. Evaluation of (t−r)/(t−s) at a rational divisor, followed by a quadratic character at a good reduction prime, kills principal divisors by Weil reciprocity and defines the stated parity homomorphism. The verifier checks good reduction, every claimed rational point, the roots, the nonzero character inputs, every possible monic factor of degrees one through three at the irreducibility prime, and every nonzero subset of matrix columns. Full binary column rank forces every torsion relation's coefficients to be even. Repeated halving proves independence modulo torsion.

This establishes that the ordinary rank-below-genus Chabauty criterion cannot apply directly to these seven genus-two Jacobians. It does not determine their whole Mordell–Weil groups, prove that all other rational-point methods fail, or establish the original LCM conjecture.

## Joint projection identity

I read `search2/experimental/JOINT_PROJECTIONS.md`. For d=st pairwise differences, at p>d each of d pairs forbids at most one slope residue modulo p when testing an exponent above the shared valuation. Among d+1 consecutive slopes one avoids all forbidden residues. This proves exact recovery of the shared LCM valuation at p>d. The product statement follows from Gauss's lemma and integer forward differences: multiplying the Newton basis by d! clears denominators, so the fixed divisor of a primitive degree-d polynomial divides d!. Both arguments include zero projection values correctly by taking gcds of the whole list.

## The all-length Lean projection theorem

I read all of `c/ProjectionInterval.lean` and its actual compiler receipt and import sidecar. Its SHA-256 is `ab48d41ad6a09410c36bdb6067d113f4d76b4908b1698379c771f391ee76f816`. The source picks owners of the maximum p-adic valuations in both intervals, transfers the exponent using the LCM equality, and uses divisibility of the positive owner difference. The natural-number subtraction endpoints are proved by `omega` from k>0 and n+k≤m. All four exported theorems therefore have the intended original collision hypothesis, including k=1.

It also proves the interval LCM divides the initial LCM times the corresponding binomial coefficient, using the previously checked defect divisibility and the exact rising-factorial identity. The final inequality uses (m+1)^k as the product lower bound. No prime-distribution estimate is assumed or formalized in this module. The first compiler invocation returned zero, without warnings, and printed only `propext`, `Classical.choice`, and `Quot.sound` for the four declarations.

## Endomorphism certificate data

The independent standard-library program `verify_endomorphism_certificate.py` reconstructs the finite-field factor degrees for six sextics, and counts the exceptional curve directly over both F_p and F_(p^2) using square tables. It verified the complete data in `general/endomorphism_check.json`. This implementation imports none of the producer's arithmetic routines.

For each of the six sextics, irreducible reduction gives transitivity. A 5-cycle rules out block systems of sizes 2 or 3, hence the degree-six permutation group is primitive. The third factorization supplies a transposition, directly or by cubing an element of cycle type (1,2,3). The graph of conjugate transpositions in a primitive group is connected, so the group is S_6. Zarhin's Theorem 2.1 in *Hyperelliptic Jacobians without complex multiplication* (1999 preprint, Mathematical Research Letters 7 (2000), 123–132) applies: in characteristic zero, degree at least five and Galois group S_n or A_n imply the geometric endomorphism ring is Z. The primary theorem was read directly at https://arxiv.org/pdf/math/9909052, page 2; DOI https://doi.org/10.4310/MRL.2000.v7.n1.a11.

For the exceptional 4/3 case the independently checked ordinary reductions are (p,a1,a2)=(19,−4,36) and (29,−2,−30). The real quadratic discriminants are 24 and 356, so the real fields are Q(sqrt(6)) and Q(sqrt(89)). The quadratic-extension norm discriminants are 4260 and 320. Each is nonsquare both in Q and in its real quadratic field, giving non-Galois quartic CM fields with exactly one quadratic subfield. Ordinarity rules out a power of Frobenius becoming real (its two conjugate p-adic valuations differ), so every positive power generates its whole quartic field. The faithful Tate-module centralizer then bounds the geometric endomorphism algebra of each reduction by that field; Frobenius already supplies the full four-dimensional subalgebra. Specialization injects the characteristic-zero geometric endomorphism algebra into both fields. A common subfield can have degree only 1, 2 or 4; the different unique quadratic subfields exclude the latter two cases. This establishes endomorphism algebra Q, hence integral endomorphism ring Z, also for 4/3.

These statements rule out additional geometric endomorphisms of these Jacobians. They do not classify the rational points or rule out number-field covering calculations.

## Rational two-torsion on the plane quintics

I read all of `search2/experimental/PLANE_TWO_TORSION.md`. The exact rational-polynomial division independently confirms its critical-value identity and the nonsquare discriminant, which establish affine smoothness for the seven positive ratios. Infinity is smooth and consists of one degree-five Galois orbit. The independent irreducibility replay matches the frozen receipt byte for byte.

The divisor proof of the equivariant exact sequence is complete: rescaling u to norm one and taking 1+u produces an invariant representative; an invariant principal divisor has an invariant or anti-invariant generator; their orders on all ramification points are respectively all even or all odd. This gives the even-subset invariant modulo complement and proves injectivity of pullback for the ramified cover. An invariant representative with trivial subset invariant descends as a divisor. Surjectivity follows by dividing the doubled class on the base Jacobian by two over the algebraic closure. These constructions are independent of choices and commute with Galois.

For a rational 2-torsion class on the plane quintic, norm lands in the already trivial rational 2-torsion of the genus-two quotient. The class is consequently invariant under the sign involution. Choosing the subset representative omitting the rational origin removes complement ambiguity; an even Galois-invariant subset of the single orbit of five infinity points must be empty. Injective pullback then descends the class to zero. Finally, a rational function of even order at every geometric affine point has a common order at all five infinity points; degree zero forces that order to be even as well. Half its divisor is rational and has trivial class, hence has a rational generating function. The claimed constant-times-square conclusion follows.

Thus the result excludes geometrically nontrivial rational quadratic covers unramified on the affine curve, in arbitrary degree. It does not exclude covers ramified at affine points, number-field covers, or the original integer solutions. The proof is a reviewed mathematical argument with exact finite irreducibility certificates; it is not an end-to-end Lean formalization of these algebraic-geometric facts.

## Remaining review boundaries

The newer cyclic Chabauty and full pencil enumeration require their own exact source and certificate review. A finite selected-ray search is not complete Mordell–Weil coverage. Local character feasibility is not existence of a rational or integer solution. Any packet containing these later experiments must preserve these limitations and must not promote them to a verified full solution.
