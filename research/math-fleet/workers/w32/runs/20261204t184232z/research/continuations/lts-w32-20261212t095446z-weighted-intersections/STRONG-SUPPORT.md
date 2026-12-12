# Strong support-product recovery and actual far-pair construction

Research only. This improves the intersection obstruction substantially by combining the pair budget with actual support, rather than treating arbitrary mismatch sets as equally eligible.

At any occupied pin a=alpha_t x, retain the active rows J and P=product of their primes. For actual label L, put S={p in J : p does not divide L}. Every target w=alpha_s b with that label has S subset D=(t xor s) intersect J. For p in D minus S, the linear residue identity in WEIGHTED-INTERSECTIONS.md forces the pin Gaussian factor to divide b (the opposite target factor is built into alpha_s). Therefore

    product(D) <= N(b) product(S).

For ANY two distinct physical targets at that label, the ideal theorem gives N(w-w') divisible by P*product(S), since both mismatch at every prime in S. Their squared difference is <=4Q R_B^2. Hence every nonsingleton actual pinned label has

    product(S) <= 4 Q R_B^2 / P.

Combining, every target for which product(D)>4 Q R_B^2 N(b)/P has a singleton label among ALL opposite targets, not merely other large-mismatch points. This is a rigorous arbitrary-mask result without genericity, clean-target fractions, angular code, or reciprocal-mass assumptions. In particular for a clean center pin every target with mismatch product >4 R_B^4 has a unique actual label, even if its base contains active primes.

For any two occupied pin tags, take J_0 their common-active differing rows as in REVIEW.md, with product P_0. Let P_1,P_2 be each pin's full active product. Every target has restricted mismatch product >=sqrt(P_0) to at least one pin. If

    P_0 > max_i (4Q R_B^4/P_i)^2,

all such far targets have singleton labels, so K>=n/2. If pin base norms are <=R_A^2, Q/P_i<=R_A^2 and D/P_0<=R_A^4 for the full two-pin mismatch product D. A sufficient uniform condition is

    D > 16 R_A^8 R_B^8.

For common radius R this is D>16 R^16, improving exponent 28 in REVIEW.md. For two clean pins, D>16 R_B^8 suffices (complementary clean pins: Q>16 R_B^8). These are strict sufficient thresholds; no global planar obstruction is asserted. For positive-proportion large-mismatch target sets, any fixed lower fraction of such singleton labels also excludes root scale.

## Explicit attained far-pair witnesses below the CRT period

At a clean center alpha_t and target tag s, let gamma be the product of pin factors on mismatches D; write alpha_t=g gamma, alpha_s=g conjugate(gamma). Choose target base vectors

    b1=1+(-1+i)gamma, b2=1+(1+i)gamma.

Both have real-even imaginary-odd parity. Set c=gamma/conjugate(gamma). The difference b2-b1=2 gamma and Re((b1-c)conjugate(gamma))=-N(gamma), so N(b1-c)=N(b2-c). Multiplication by alpha_s gives genuine equal pinned labels. Both bases are 1 modulo gamma, hence no designated erased mismatches. Their norms are <=(1+sqrt(2P_D))^2, and N(gamma)=P_D. For P_D>=sqrt(Q) these are actual far pairs, and for P_D/Q tending to zero their physical radii are o(Q). By choosing mismatch and complement blocks with both products growing and mismatch product >= complement product, this can occur along a sequence; it only certifies selected far collisions, not a complete palette bound.

Include both complementary center pins and their negatives, choose H distinct target tags in complementary pairs, assign each tag to its far center, use both bases and their negatives, and let A contain -i times the target points alongside centers, B=iA. Rotation by -i swaps the colors because A=-A, so every designated collision is genuinely bilateral. Exact experiment compares conjugated-base controls at identical cardinality, primes, base norm multiset, antipodal symmetry and maximal raw radius. All physical coordinates checked distinct, parity disjoint, primitive normalized spectrum and subperiod as recorded. Complete cross-distance counts include every mixed edge. This is a separate bounded experiment, not an independent replay of the initial construction. The source checks every actual support predicate, erasure budget, equal-label support pair and strict singleton criterion at every pin. No external independent reviewer, no official root proof, no checker modification. Parameter selection by worker.
