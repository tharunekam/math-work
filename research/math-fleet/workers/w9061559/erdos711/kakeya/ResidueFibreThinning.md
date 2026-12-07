# A linear progression-length gain by residue classes

Let K_k(n) be the minimum size of a finite set of integers containing a progression of length k with each difference from 1 through n. Write R_k(D) for the same extremal size with the nonempty direction set D prescribed. All progressions may be translated independently.

## Exact finite transfer

If p is prime, a is a positive integer, Q=p^a, and Qr≤k, then

    R_k(D) ≥ Q R_r({d∈D : p does not divide d})

whenever the set on the right is nonempty. In fact take any witness A, and for each c=0,...,Q−1 form E_c={ (x−c)/Q : x∈A, x≡c mod Q }. Along a row whose difference is a unit modulo Q, every block of Q consecutive indices visits every residue once. The indices which hit c form one progression in the index variable of difference Q. Thus E_c contains at least r consecutive points of difference d for every unit row, simultaneously. Sum |E_c| over all c. This statement does not require random starts, a common window, or bounds on the diameter of A.

For all directions this gives a comparison at two lengths with the cutoff n unchanged:

    K_k(n) ≥ [Q/(1+floor(log_p n))] K_r(n).

Choose a smallest E_c. For d=p^v e≤n with p not dividing e, E_c contains an r-term progression of step e, so p^v E_c contains one of step d. The union of p^v E_c for 0≤v≤floor(log_p n) is a valid witness for K_r(n), of size at most (1+floor(log_p n))|A|/Q.

In particular, for fixed 0≤θ<η, take k=ceil(n^η), r=max(2,ceil(n^θ)), and a prime p between one third of k/r and k/r for large n, with Q=p. Then log_p n stays bounded in terms of the exponent gap and

    K_k(n) ≫_(η−θ) n^(η−θ) K_r(n).

The prefactor is uniform in n. For θ=0 the same conclusion holds with any fixed r, adjusting the constant. Both lower and upper logarithmic limiting exponents for K_ceil(n^η)(n) therefore grow with slope at least one when compared between two fixed positive exponents. This is a lower bound, not a claim about existence of the limits.

## Transfer with exactly the same arbitrary direction set

Let p_1,...,p_t be distinct primes with product greater than n. Choose powers Q_i=p_i^a_i≤k/r, each a_i≥1. Then for every nonempty D⊆[1,n],

    R_k(D) ≥ R_r(D) / (∑_{i=1}^t 1/Q_i).

For each i, choose a smallest Q_i-fiber E_i of a minimizing witness A. The set E_i supports every direction not divisible by p_i at length r. Since no d≤n is divisible by all the p_i, the union of the E_i supports every d∈D. Its size is at most |A|∑1/Q_i. This also works with any finite cover of D by such unit sets, whether or not the product exceeds n.

If k/r=n^(δ+o(1)) for a fixed δ>0, take t=floor(1/δ)+1 distinct primes p_i=(1−o(1))k/r, all below k/r, using the prime number theorem and Q_i=p_i. The strict inequality δt>1 ensures their product exceeds n eventually. Therefore

    R_k(D) ≥ (1/t−o(1))(k/r) R_r(D)

uniformly in D. In particular any subfamily D on which expansion is poor at length k must also have correspondingly poor expansion at length r, with precisely the same direction labels. For fixed k,r only the stated exact cover condition is needed.

## Arbitrary direction sets and fixed length patterns

Let T⊆{0,...,r−1} be fixed. Suppose every finite integer set B supports a translate of dT for at most C |B|^α distinct positive d, with α≥1. In the finite transfer use any prime p≤k/r and B equal to a smallest E_c. It follows that

    |A| ≥ p (|{d∈D:p∤d}|/C)^(1/α).

Here is a uniform estimate even when D is adversarial. Put X=floor(k/r) and take the primes X/2<p≤X. Each d≤n contributes at most log(n)/log(X/2) incidences to the count of these primes dividing elements of D. By the prime number theorem the number of available primes is asymptotic to X/(2 log X). Consequently for some p the retained fraction of D is at least 1−O(log(n)/X). This tends to 1 for k/log n tending to infinity and fixed r. In particular, for every fixed η>0, k=ceil(n^η), and all nonempty D⊆[1,n], uniformly in all the starts,

    |A| ≫_(r,α,C) k |D|^(1/α)

for sufficiently large n. If D consists of primes greater than X, no directions are lost for any eligible p. For D=[1,n], any eligible p discards at most floor(n/p) labels.

The three-point and four-point patterns and the Katz–Tao finite-projection bounds are described in PatternThinning.md. Substitution gives |A| ≫ k |D|^(6/11) and |A| ≫ k |D|^(4/7), respectively. The linear factor in k strengthens the previous factors k^(29/33) and k^(23/28) in that note. More generally the Katz–Tao sums-differences exponent γ, the largest root of x³−4x+2, supplies for any fixed ε>0 a fixed finite rational projection pattern with exponent α=γ+ε. The difference projection distinguishes the direction. Clearing denominators converts the projections to a fixed finite set of integer positions on an arithmetic progression, exactly as detailed in PatternThinning.md. Taking n to infinity first and then ε down to zero yields

    liminf log K_ceil(n^η)(n) / log n ≥ η+1/γ.

For 0<η<2/γ−1 (approximately 0.194), this exponent is strictly above min(1/2+3η/2,2/3+η) in GrowingLengthIncidence.md. It also exceeds the previous fixed-pattern exponent (1+η)/(γ+ε) including its extra thinning contribution η/|T| whenever 1/α+1/|T|<1. IntervalLocalization.md already obtains the same linear length factor and the same exponent for full directions. For arbitrary direction sets its dyadic argument loses a factor (log(2n))^(1/α). The fiber argument removes that loss when k/log n tends to infinity, and compares the exact extremal sizes for the very same D at two lengths. No claim here improves the published global 4/3 matching exponent. The gap 1−1/γ at very small η persists. No historical priority is asserted.

For the registered modular child take an integer modulus M>nk. Each row lifts from its first residue representative using at most two consecutive copies of a representative set for A, hence the integer bound applies with a factor 2. In an nkb-slot ordinary interval, a deficient Hall family of m labels has a block of nk consecutive slots containing fewer than m/b occupied sites. That block contains k consecutive multiples of each selected label. The bound above forces

    m ≫ (bk)^(α/(α−1))

for any one fixed pattern exponent α>1 under the stated growth assumptions. This applies to unrestricted shifts and improves the small-family certificate by removing the previous loss on k. It leaves large deficient families unresolved.

## A fixed-prime recurrence for the worst density

For n≥1 let ρ_k(n)=max_{∅≠D⊆[1,n]} |D|/R_k(D), and put ρ_k(0)=0. At fixed p,Q=p^a and Qr≤k one has, without any growth assumption,

    ρ_k(n) ≤ ρ_r(n)/Q + ρ_k(floor(n/p)).

The unit directions satisfy |D_unit|≤ρ_r(n)|A|/Q by the fiber bound. For the nonunits divide labels by p and assign each chosen row to its residue class modulo p. In that residue class division by p transforms the row to k terms with the divided label. Apply the definition of ρ_k(floor(n/p)) in each class and sum over the disjoint portions of A. Empty direction classes contribute zero. Taking the maximum proves the recurrence. In particular

    ρ_k(n) ≤ (1/Q) ∑_{v≥0, p^v≤n} ρ_r(floor(n/p^v)).

Any fixed-pattern estimate gives ρ_r(N)≤C^(1/α)N^(1−1/α). Taking p=2 and Q the largest power of 2 ≤ k/r yields the explicit bound

    ρ_k(n) ≤ [2r C^(1/α)/(k(1−2^(−(1−1/α))))] n^(1−1/α)

for k≥r and α>1. This last bound requires neither a prime number theorem nor k≫log n.

## Sources and verification

The residue-class arguments above are elementary. For the external fixed-pattern inputs see N. Katz and T. Tao, *Bounds on arithmetic projections, and applications to the Kakeya conjecture*, and *Recent progress on the Kakeya conjecture*, Theorem 3.3 and its discussion of SD(1.675...). For the progression formulation see B. Green and I. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*. For the existing unrestricted matching upper bound see K. Chen and S. Korsky, *Improved Bounds for Distinct Multiples in Intervals*, https://arxiv.org/abs/2607.26450. This is a written theorem. The companion finite replay tests the residue and valuation transformations rather than the external sums-differences theorem.
