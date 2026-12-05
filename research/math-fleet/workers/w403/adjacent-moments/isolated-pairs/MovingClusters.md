# Simultaneously moving a fixed cluster of exceptional indices

For a finite set P of positive exponents write W_b(P)=Σ_I (b)_|I| ∏_{i∈I}2^i, where (b)_j is the rising factorial. Fix a finite low exceptional set T and a finite nonempty higher shape U with minimum zero. Put d=|U| and move the whole latter shape to K+U, where K>max T. Its target has the form

Y(K)=A+a₁2^K+…+a_d 2^(dK), with A=W₃(T) and a_j=(3)_j W_(3+j)(T) e_j(2^u:u∈U)>0.

All candidate ordinary supports are finite and are unrestricted in index, size and parity.

## One higher mark on every base

Here C=3W₄(T) is 3 modulo 4 and Y(K)=A+C2^K. Above 2^K>max(A,C), any equality has an ordinary support wholly below K. Indeed, the low ordinary prefix P must have W₁(P)=A+z2^K for some z≥0. If z>0 then W₂(P)≥W₁(P)>C and a high mark overshoots. If z=0 a high mark is necessary, and the first high exponent must be K because C is odd. Two high marks already contribute more than C2^K. One high mark would require W₂(P)=C, although W₂(P) is 1 modulo 4. For two target collisions K<K′, the second support agrees with the entire first one below K and must insert K itself. It follows that K′>2K.

NoHighMark.lean and UniversalSpacing.lean kernel-prove this for arbitrary A≥0 and C=4c+3. The finite extension model and the complete low-word transfer come from the consecutive-triples and isolated-pairs directories. These theorems include possible realizable low values A. The proof works even if the two ordinary supports have different sizes. The finite-word interpretation of 3W₄(T) is checked in MovingMark.lean.

## A fixed rejected low value and any number of higher marks

If W₃(T) has no ordinary realization, at most O_d(log H) higher translates K≤H can collide after an effective initial segment depending on T and U. The coefficient of this logarithmic bound can be chosen to depend only on d. The conclusion includes any adjacent pattern among the fixed higher offsets.

Use the binary inverse for A described in AdjacentTriples.md in the sibling isolated-pairs directory. Its increasing prefixes eventually have W₁(P)>A: positive residuals strictly decrease until they either vanish or overshoot, and vanishing was excluded. In the resulting infinite inverse every next exponent e is v₂(W₁(P)−A). For K after the last selected exponent of P and at most e, P is exactly the ordinary prefix below K in any match. For all K with 2^K>A+Σa_j, there can be at most d ordinary marks ≥K because d+1 such factors alone exceed Y(K). Write their exponents h₁,…,h_r, r≤d.

With P fixed the prospective equality is a zero sum with at most d+2^r terms. Its negative constant W₃(T)−W₁(P) and its d positive terms a_j 2^(jK) are accompanied by negative terms −(|I|)! W_(|I|+1)(P) 2^(Σ_{i∈I} h_i), one per nonempty subset I. The terms can be partitioned into inclusion-minimal zero subsums. In the part containing the constant, at least one positive target term appears.

For any minimal zero sum Σ b_i 2^x_i=0 with fixed nonzero integer coefficients, there are only finitely many possible differences between exponents, up to a joint shift. The bound is independent of the coefficients. Two summands attain the smallest valuation, since one odd summand cannot cancel a sum of even integers. Once this pair is chosen, their exponent difference is fixed by v₂(b_i)−v₂(b_j). Merge them into a single fixed coefficient at one of their exponents. A common negative power of 2 in the new coefficient can be cleared from the whole relation if necessary; equivalently take the smaller of the two exponents as the merged exponent. A proper pair cannot cancel exactly in a minimal sum of more than two terms. Recursion gives at most ∏_{q=2}^m binom(q,2) relative patterns on any specified m terms. Since the constant has exponent zero, membership of the term a_j 2^(jK) fixes K. Thus a given inverse gap permits at most a constant depending only on d possible K. For example one may sum 2^(d+2^r)·∏_{q=2}^{d+2^r} binom(q,2) over r≤d.

Put E=Σ_{i∈P}i and c=bitlength(A+Σa_j). A gap ending at e matters only when E<de+c, since W₁(P)≥2^E. On inserting e, the positive quantity E−c then grows by at least a factor 1+1/d; intervening steps only increase it. Once E≥dH+c no more gaps through H can yield a solution. This proves the logarithmic claim. For example, a single initial exceptional mark and two initial consecutive exceptional marks each have rejected W₃, at every translation, as proved in AdjacentTriples.md.

## If the low value is realized

If W₁(P)=W₃(T), this P is the unique ordinary realization. It is the entire ordinary prefix below K for all sufficiently large K. In this case infinitely many colliding translates force a genuine polynomial family with a tightly constrained leading term.

For infinitely many solutions take the same r≤d and the same partition and valuation-merge choices for all nonconstant terms. There are only finitely many possibilities. They impose fixed differences between the affine forms jK and Σ_{i∈I}h_i that occur in any one minimal part. Along an infinite subsequence, choose two solutions with strictly increasing K and componentwise nondecreasing gaps (h₁−K,h₂−h₁−1,…,h_r−h_(r−1)−1). This is the elementary increasing-pair property of finite tuples of nonnegative integers, obtained by taking an infinite nondecreasing subsequence successively in each coordinate. Extrapolating their difference gives an entire integral ray of solutions: each cluster retains all its relative exponents, the clusters still sum to zero, and the distinct high exponents stay ≥K.

On the ray write K=K₀+nL and h_i=h_i₀+n l_i, with l_i≥L>0. The two sides are polynomials in 2^n, equal for every n≥0. All their coefficients are positive. Their nonconstant degrees on the exceptional side are precisely L,2L,…,dL. Each l_i is therefore a positive integer multiple α_i L, and Σα_i=d from the top degree. Comparing the top coefficients and removing their explicit powers of 2 gives the necessary equality

W_(r+1)(P)=F W_(d+3)(T),  F=oddpart((d+2)!/(2r!))>1.

If an odd prime p divides r+1 then p divides F, while W_(r+1)(P)≡1 mod p. Hence r+1 must be a power of two. If the least exponent of the nonempty base T is R, the least of P is also R, since W₁(P)−1 and W₃(T)−1 each have the valuation of their least weight. Thus

R+min(v₂(r+1),v₂(d+3)) ≤ v₂(F−1).

Indeed all nonconstant terms of W_b are divisible by b2^R. Consequently the realizable-base branch has only finitely many K whenever 2^R>(d+2)!/2. If T is empty, both base rows are 1 and F>1 rules out the identity directly. For d=2, r=2 is impossible since 3 divides r+1. For r=1 the lone exponent must have slope 2L and cannot create the nonzero degree-L coefficient. Thus every fixed base and fixed two-mark high shape satisfies the logarithmic bound or a finite stronger conclusion, even at small R.

## Counting both adjacent triple orientations

The previous triple proof excludes K below cR² with an absolute c>0 for R≥10 in each orientation. The per-R bound therefore improves to O(1+log(H/R²)). For the lower pair use strict doubling starting after cR². For the upper pair each potentially relevant inverse gap contributes at most two K. The first such gap above cR² raises the prefix exponent sum to at least cR²; further relevant gaps raise E−bitlength(A+C+D) geometrically. Only R≤C√H remains. Summing 1+log(H/R²) over this range gives O(√H), for instance by partitioning R into successive dyadic ranges below √H and summing (j+1)2^(−j). This removes the logarithmic factor in the displayed coarser global bound of AdjacentTriples.md.
