# Prescribed representation counts outside a set of square-root exponent

Let F be a nonnegative nondecreasing function on the positive integers with uniformly bounded dyadic increments:

    D₀ = sup_k (F(2^(k+1)) − F(2^k)) < ∞.

There is a single A⊂N₀ and a constant C_F such that r_A(n)≥F(n)−C_F for all n≥2. Outside a set H with |H∩[0,N]|≤sqrt(N) exp(O_F(sqrt(log N))), the stronger bound |r_A(n)−F(n)|≤C_F holds. In particular F(n)=c log n is allowed for every c>0. The witness depends on F.

## Retaining and thickening the digit layers

Use the sets D, E and the shifts s_k from coded-shifts.md, for k≥128. The translates E+s_k are disjoint, D⊕E=N₀, and the union of the intersections D∩(E+s_k) has ordered representation count at most two. Each s_k lies in [2^k,2^(k+1)). These statements persist when any subcollection of shifts is retained, with D and E themselves fixed.

Take an integer m≥max(1,D₀/2). For k≥127 put b_k=floor(F(2^k)/(2m)) and retain s_k for k≥128 exactly when b_k−b_(k−1)=1. The increments are zero or one. If M(q) counts the retained shifts at most q, summing these increments gives

    M(q)=F(q)/(2m)+O_F(1)     (q≥1).

Indeed, for 2^t≤q<2^(t+1), all retained shifts below octave t are present, the contribution from octave t is at most one, and F(q) differs from F(2^t) by at most D₀. Small q and the initial offset b_127 affect only the constant.

Let S be D united with the retained translates. As in coded-shifts.md, r_S(q)≥2M(q)−2 everywhere and r_S(q)=2M(q) whenever q lies outside the original exceptional set H₀=(D+D)∪(E+E+C+C), where C denotes all the original shifts. Thus the thinning can only reduce the set in which the original proof allows a failure.

Now set A=mS+{0,...,m−1}. If n=mq+r with 0≤r<m, then exactly

    r_A(n)=(r+1)r_S(q)+(m−1−r)r_S(q−1),

with r_S(−1)=0. Among ordered residue pairs in [0,m−1]², r+1 pairs sum to r, and m−1−r pairs sum to m+r. Thus both coefficients are nonnegative and their sum is m. For q≥2, monotonicity and the dyadic bound give F(n)=F(q)+O_F(1)=F(q−1)+O_F(1), since n/(q−1) is bounded by a constant depending only on m. The lower estimate follows for all n. Both additive estimates hold at once outside the fibers with q or q−1 in H₀. Their count up to N is bounded by 2m times |H₀∩[0,N]| plus a finite initial term, proving the stated envelope.

## The size of the actual failures in this witness

For a fixed c>0 take F(n)=c log n. For every fixed relative tolerance ε>0, the number of integers 2≤n≤N with |r_A(n)−c log n|>ε log n is N^(1/2+o(1)). The upper bound follows from the absolute-error estimate. For a direct lower bound put b=floor(log₂(N/m)), and let d_b be the number of the original low-digit positions below b. The digit blocks give d_b=b/2+O(sqrt b). At least half of the 2^d_b binary subsets of these positions have size ≥floor(d_b/2). For each associated integer x∈D, partitioning its one-bits between the two summands gives at least 2^floor(d_b/2) ordered representations of x in D+D. All such x obey mx≤N. Because D⊂S and the fiber at mx contains every representation from mD+mD, these N^(1/2+o(1)) distinct targets each have at least N^(1/4−o(1)) representations, beyond the stated tolerance for large N. This also proves the same exceptional exponent for any fixed additive tolerance greater than C_F.

There is a quantitative subsequence effect. For b=(j+1)^2 one has d_b=b/2+sqrt(b)/2, since b ends exactly at the midpoint of digit block j. At N=m·2^b the same lower bound on the number of actual failures is at least (1/2) sqrt(N/m) 2^(sqrt(b)/2). This constrains this specific digit construction.

An exhaustive JavaScript replay of the exact thickening identity used every subset of [0,w−1], w=1,…,8, each m=1,…,6, and each 0≤n<2mw. Direct ordered convolution agreed in all 150,612 fibers over 3,060 choices of (w, subset, m). These results are ordinary mathematics and finite checks. The finite exceptions at each scale include unbounded normalized spikes as the scale increases. The original all-integers limit is still open.

## How many summands must change to repair a digital witness?

Let B be any set with r_B(n)=O_B(log(n+2)) for all nonnegative n. For A from this construction one has

    |A∩B∩[0,N]| ≤ N^(1/4) exp(O_(F,B)(sqrt(log N))).

To prove this, split the portion of A through N into at most O_F(1+log N) pieces lying in translates of mD or mE. There are only m choices of the residue digit, and only O(1+log N) shifts have reached the prefix. Take T to be the intersection of any one of these pieces with B∩[0,N]. The original digit-sum bounds imply |T+T|≤sqrt(2N) exp(O(sqrt(log N))): removing the nonnegative translation and the factor m reduces the count to a prefix of D+D or E+E. Each ordered pair from T has sum at most 2N, with at most O_B(log(N+2)) ordered pairs per sum. Hence |T|²≤O_B(log(N+2)) |T+T|. Summing the resulting cardinality bound over the pieces proves the claim.

In particular, let F(n)=c log n and suppose B were a solution to the full problem with any positive limiting coefficient. Both A and B then have at least a positive constant times sqrt(N log N) summands through N, since their cumulative ordered counts through N are bounded above by the squares of their prefix cardinalities. Their intersection is a vanishing fraction of each prefix. Although the offending target sums in the digital construction have square-root exponent, repairing it to a full solution would require replacing asymptotically almost every summand.

## Classical precedent

Erdős and Nathanson's Theorem 2 gives a basis of order two with exactly one unordered representation outside O_ε(N^(1/2+ε)) exceptions. Their mixed-radix proof supplies the underlying idea of uniquely representing all numbers across digit classes and bounding sums within one class. The coded shifts, their Sidon intersections and the thinning above allow the target count to grow with n. No mathematical priority claim is made. [P. Erdős and M. B. Nathanson, *Minimal asymptotic bases for the natural numbers*, Journal of Number Theory 12 (1980), 154–159, Theorem 2](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf).
