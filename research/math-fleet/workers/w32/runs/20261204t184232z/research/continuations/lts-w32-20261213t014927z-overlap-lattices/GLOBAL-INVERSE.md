# Global inverse theorem, boundary pins, and interior prime powers

Research only; complements OVERLAPPING-CLASSES.md. The exact balanced root remains open.

## Quantitative global inverse for arbitrary binary masks and quotas

Use the notation of OVERLAPPING-CLASSES.md, with extreme binary words, nonzero unit-at-P multipliers, balanced n and radius r>=1. Let K be the COMPLETE attained palette and eta=K/n. The proved pinned separation and convex-polygon perimeter argument give, at every pin in word a,

    K >= sum_b |V_b| min(1,sqrt(2D(a,b))/(8r)).                 (I)

Indeed for D>2r^2 each class contributes its entire cardinality, while for D<=2r^2 a fiber has size at most 8r/sqrt(2D); distinct word palettes at the pin are disjoint. No average or heuristic norm-representation bound is used.

Assume eta<1/4. Put T=512 r^2 eta^2. For every pin, the total opposite cardinality in classes with D>=T is <=n/4, since each of those terms in (I) is at least 4 eta times its quota. In particular T>1 (otherwise all targets would be counted). Therefore any two A pins share an opposite target word at mismatch product <T to both; there are at least n/2 such targets. Weighted Hamming distance has the multiplicative triangle inequality D(a,a')<=D(a,b)D(a',b), so all same-color word mismatch products are <T^2. The same holds in B. Finally for arbitrary cross words a,b, pick b' close to a, then D(a,b)<=D(a,b')D(b',b)<T^3. Thus

    max within-color D < (512 r^2 (K/n)^2)^2,
    max cross-color D < (512 r^2 (K/n)^2)^3.                 (II)

Equivalently K/n >= min(1/4, D_cross_max^(1/6)/(sqrt(512) r)), with the analogous exponent 1/4 for the within-color diameter. In the desired little-o regime a necessary condition is

    D_cross_max = o(r^6/(log n)^3),
    D_within_max = o(r^4/(log n)^2).

This rules out arbitrary nonuniform masks having even one widely separated pair when multiplier radii are too small. It does not force the UNION of all changed prime factors to have small mass, since many rare differing bits may be spread across the mask. It is an inverse theorem for actual K, not an independent sufficient construction condition.

A separate minority-mass consequence: with word frequencies a_p,b_p of the upper extreme under uniform random endpoints, E[log D]=sum k_p log(p) [a_p(1-b_p)+(1-a_p)b_p]. This is >=sum k_p log(p) min(b_p,1-b_p), and likewise for A. If either weighted minority sum is >=delta log P for fixed delta>0, then at least delta/(2-delta) of all mixed edges have log D>=delta log P/2, by bounding log D between 0 and log P. Some pin has that fraction of large-mismatch targets. If 2r^2<P^(delta/2), it follows that K>=delta/(2-delta) n. This uses arbitrary quotas, not only full parity boxes.

## Interior exponent boxes: a boundary pin resolves absolute-mismatch ambiguity

At a fixed word a, the exact label gcd decodes all |a_j-b_j| even for arbitrary exponents. If a is an endpoint of the target exponent interval in every coordinate (e.g. the zero word), then each decoded absolute difference determines b uniquely. More generally if t coordinates of a are strictly interior to the possible target intervals, there are at most 2^t candidate target words per decoded mismatch, hence K >= 2^-t times the pinned capacity sum. This is only a lower bound from the number of compatible words, not a claim that all those words actually collide.

Take full exponent boxes 0<=a_j<=k_j with parity of sum separating colors, some k_j odd so that the cardinalities are equal, and uniform multiplier quota m. The all-zero pin is available in A and its word decoder is injective. If total sum k_j even, b->k-b pairs the odd words and their D products equal P. If total sum odd, reflect every coordinate except one with odd k_j; the paired D products are >=P/p_j^k_j. Hence at least half the targets at the boundary pin are injective, and K>=n/2, under the respective strict thresholds 2r^2<sqrt(P) or 2r^2<sqrt(P/p_j^k_j). This extends the previous binary parity-box obstruction to arbitrary exponents. The other pins can have many candidate word ambiguities without defeating the boundary witness.

## Genuine interior collisions

The new prime-powers.mjs and independent power-replay.py enumerate all 218,880 mixed edges in twelve balanced configurations, six interior exponent boxes and their unit-rotated controls. All share the same multiplier norm multiset, word quotas and prime powers; controls rotate B multipliers by i. Every label has exact gcd P/D and the complete spectra have gcd one. All configurations have radius o(P) in the sense of the finite strict test radius<P, not a claim of asymptotic compression or a common scalar modulus: P is the orientation period and the spectrum gcd is one.

All selected constructions improve their complete palettes: n=48,96,72,120,144,240 give K=321,931,700,1428,1583,2843 versus controls 561,1847,1242,2805,3022,5544. There are 5,720 actual cross-tag pinned collision pairs across the twelve cases, 5,704 explained by reflection through the radial pin line, and 16 beyond-reflection cross-radial pairs. In particular the constructed P=5^2*101^3 case has eight actual beyond-reflection pairs. For example pin=(182305,13130), targets=(48177,89486),(127361,-131098) have the common squared label 23820559120, target exponent tags (0,1),(2,1), pin tag (1,1), and mismatch D=5. The target multipliers (1,-20),(1,-36) have different norms. This is genuine cross-radial reuse, not an inferred envelope. However all observed pinned fibers have size at most two, including all cross-tag fibers; no growing multiplicity or root certificate is obtained.

Reflection explanation: when a pin multiplier is positive real and b+c=2a coordinatewise, the quotient alpha_b/alpha_a is the conjugate of alpha_c/alpha_a. A conjugation-invariant multiplier mask therefore supplies a reflected target pair. Reflection preserves target radii and cannot explain the 16 cross-radial pairs. For the 56 same-tag collision pairs in these experiments, the exact sharper parity divisor (1+i)h was checked; an additional replay verifies the 48 binary-mask pairs and uses the improved D>2r^2 threshold. Separate-language counts agree, although both implementations and ordinary review are by this worker, not an external reviewer.

## Polynomial-density class-pair obstruction

For any extreme or interior exponent class pair with D>=P^delta (fixed delta>0), both multiplier counts m=P^(mu+o(1)), r=P^(gamma+o(1)), the displacement multiplicity bound in OVERLAPPING-CLASSES.md is P^(max(0,2gamma-delta)+o(1)). Its quotient norm is <=4r^2D<=P^(2gamma+1+o(1)); the classical sum-of-two-squares representation bound 4 tau(L) is P^o(1) uniformly on this range. Therefore the actual class-pair palette satisfies

    K >= P^(2mu-max(0,2gamma-delta)-o(1)).

If all class quotas are m and the number of classes is bounded by tau(P)=P^o(1), then n=P^(mu+o(1)); for mu>max(0,2gamma-delta) this excludes even a linear-size palette. In particular polynomial-radius full-density multipliers do not work when any mismatch is a fixed positive power of P, including radii beyond the small-radius boundary theorem. This is not an obstruction to genuinely sparse multipliers with noncoprime selected-prime norms, or to models outside the orientation factorization. Those are the meaningful remaining escape routes.

## Independent ordinary review and caveats

The gcd proof uses reduction modulo a Gaussian prime, not merely rational mod-p cancellation; with h and conjugate(h) coprime and multiplier norms units at every selected prime, exactly one cross term remains nonzero. For odd P, parity is necessary and gives the extra ramified factor independent of the odd split factors. The polygon perimeter bound applies to convex cyclic order even when the circle center is outside the multiplier disk. The global inverse uses actual pinned palettes and weighted triangle products; it is only valid for binary unique decoding (or suitably boundary-pinned variants), not arbitrary interior tags without the ambiguity loss. The full box proof relies on the zero corner having a nonempty quota. The finite controls are not optimal lattice controls; no novel historical priority or unrestricted root solution is claimed. The new ordinary number-theoretic theorems are not fully formalized.
