# Weighted effective-width obstruction for actual Eisenstein strip masks

Classification: RESEARCH_ONLY. Exact root remains open. This argument extends the previous valuation-spread certificate by extracting a variable-width analytic obstruction; the underlying exact product inequality with local residue counts was already obtained in generation 178.

## Definitions and local sharpening

Write N(x+yω)=x²−xy+y², with ω²+ω+1=0. A split prime p has two distinct roots of that polynomial; the two projections identify the residue ring with F_p×F_p, and N is their product. In an exclusive strip mask, each occupied point has exactly one coordinate in its designated set S_p,T_p, with both sets of cardinality q_p. Either simultaneously complementing both strip sets or interchanging the two projections preserves eligibility. For a pin a and positive integer squared label L with p∤L, let r_p(a,L) denote the number of eligible residues (u,v) satisfying (u−u_a)(v−v_a)=L mod p. If L is attained, r_p≥1. If the pin has u_a∈S_p and v_a∉T_p, there are at most q_p−1 choices of u in the first orientation (u_a is excluded), and at most q_p choices of v in the second. The other pin orientation is symmetric. Therefore r_p≤2q_p−1 (and also ≤p−1). Applying the simultaneous complement gives the same inequality with min(q_p,p−q_p). This sharper −1 does not require injectivity of the physical mask modulo p.

## Exact certificate and effective width

Suppose k distinct actual opposite targets lie on the circle N(b−a)=L. Put B equal to the split-prime part of L, and let J be any subset of selected primes not dividing L. Write f(k,r) for the minimum number of equal-bucket unordered pairs among k objects in at most r buckets. If k=ra+t, 0≤t<r, then 2f(k,r)=ra(a−1)+2ta: moving one element from a bucket at least two larger than another decreases the count, so the minimum uses sizes a and a+1. Exact expansion gives

    2r f(k,r) − k² + rk = t(r−t) ≥ 0.

The generation-178 secant valuation/cut argument and circle Vandermonde bound give

    ∏_{p∈J} p^{2 f(k,r_p)} ≤ k^k B^{floor(k²/4)}.

For completeness: the product of squared secant lengths is ≤ k^k L^{k(k−1)/2} by the complex Vandermonde determinant on a circle and Hadamard. At every p∈J, equal full residues force p² to divide the secant norm. For a split p^s||L, write e_i for one ideal valuation of b_i−a. The norm of the secant has valuation at least s−|e_i−e_j|. Summing level cuts gives ∑_{i<j}|e_i−e_j| ≤ s floor(k²/4). At inert and ramified primes the common ideal factor cancels the entire corresponding part of L^{k(k−1)/2}. Dividing the resulting lower bound for the same secant product into the upper bound gives exactly the displayed certificate. All prime contributions are independent valuations, not assumed independent physical residues.

Let S=∑_{p∈J} log p and A=∑_{p∈J}(log p)/r_p. Taking logs and using the bucket inequality gives

    k² A − k S ≤ k log k + (k²/4) log B.

For k≥1 this implies k(A−(log B)/4) ≤ S+log k. If A>(log B)/4, and N is the larger color cardinality, then

    k ≤ (S+log N)/(A−(log B)/4).

This is a pointwise bound with prime-specific weights, not an upper bound on a distinct-distance palette. For a candidate k the best subset for the relaxed exclusion inequality consists of the primes r_p<k: the summands (k/r_p−1)log p are positive exactly there. For the exact product inequality, using all primes is at least as strong as every uniform bucket bound: f(k,r) is nonincreasing in r, so replacing r_p by a common upper bound can only decrease the lower product. The exact census below compares the mixed product to the best such uniform bound over every local-count cutoff, not to every geometric packing obstruction.

## Uniform criterion with differing widths

For a fixed collection of primes put b_p=2min(q_p,p−q_p)−1≥1, S_0=∑ log p, A_0=∑ (log p)/b_p, b_*=min b_p and E=S_0/A_0 (weighted harmonic effective width). Let D be any upper bound ≥1 on all squared mixed lengths, for example D=4R² when all physical points lie in a disk of radius R. For any attained L, choose the nondividing primes; its A is at least A_0−log B/b_* since the product of distinct removed split primes divides B. Also S≤S_0 and B≤D. Consequently if

    A_0 > (1/4+1/b_*) log D,

every pinned fiber is bounded by M=(S_0+log N)/(A_0−(1/4+1/b_*)log D). Pin from the smaller nonempty color to the larger, then the complete attained mixed palette K satisfies K≥N/M.

In particular if A_0≥2(1/4+1/b_*)log D and A_0≥log N with A_0>0, then M≤4E, since S_0≥A_0 and the denominator is at least A_0/2. Thus E≤C√log N yields K≥N/(4C√log N), uniformly in color ratio; this excludes a positive-proportion little-o certificate within that conditional family, including the epsilon/H criterion. Unlike a uniform maximum-width hypothesis, arbitrarily large individual widths are permitted, provided the effective harmonic width and log-mass hypotheses hold. This is a necessary obstruction, not a proof for arbitrary masks or an existence theorem for compression.

## Exact construction and comparison

Two pools of four primes, (7,13,43,61) and (7,19,67,103), were used with widths (2,3,8,12) and (2,4,12,18). For each n=24,48,96, sample 48 strip choices (intervals, arithmetic steps, shuffled subsets), choose the 2n closest eligible physical points with the lowest radius, then optimize a balanced coloring by 64 label-deletion orders and 10,000 color-swap trials. The connected-component subset-sum test is exact for excluding the chosen labels; the greedy search is not globally optimal. All six coordinate configurations are saved with their complete palettes, active edge counts and strip sets. They are primitive and satisfy 4R²<P. Their minimum widths were separately computed by BFS and subset-sum, agreeing in all 24 prime scopes. Complete mixed-pair replay uses a separate quadratic form representation. All six improve their matched radial coloring, but simple compact controls have much smaller palettes. The pools are finite separated blocks, not a divergent-mass family.

The new mixed/uniform census includes these six masks and eleven earlier masks using minimum-width fits up to width 24. It checks all 95,472 complete mixed edges, 154,069 actual pin-label instances, 366,316 local residue counts and 1,671,927 exact integer candidate comparisons up to k=12. 2,157 strict mixed-vs-best-uniform first exclusions, 5,678 strict exact mixed-vs-prior 8q conditional cap comparisons, zero actual fibers excluded. The 26,484 analytic-cap comparisons use floating point only as diagnostic evidence, not rigorous integer certificates.

An exact strict witness is the new n=24 mask with pin (−25,−15) and attained L=823, unique actual opposite target (8,−1). Exhaustive F_p² enumeration gives r_p=(1,3,13,19) for primes (7,13,43,61). At k=5,

    7^20 * 13^4 = 2278946917726096360561
    > 5^5 * 823^6 = 971066636237757153125.

Hence no five targets can lie on that circle within the strip mask; its fiber is at most four. The best uniform bucket certificate fails to exclude any candidate k≤12 (not a claim that 12 targets exist). A separate previous n=108 witness, L=64, pin (−15,−5), actual target (−7,−5), has B=1 and r_13=3. The weighted bound is 3(1+log108/log13)<9 since 108<13². This yields cap eight without numerical log assumptions, while the previous mass-cutoff test gives only the trivial cap 108 for that tested pool. Other packing bounds may be stronger.

No construction here approaches the required epsilon/H scale. The research-only Lean extension implements the exact bucket identity, its inequality and the real-algebraic weighted cap; the full analytic argument above is not claimed kernel-formalized.

## Divisor-budget clipping refinement

A single thin prime can make the preceding coarse removal penalty 1/b_* unnecessarily large. Let λ≥0. Clipping each prime's reciprocal width gives the sharper bound

    A(L) ≥ ∑_p min(1/b_p,λ) log p − λ log B.

Indeed the nondividing sum of clipped weights is no greater than A(L); the removed terms are bounded by λ times the log of the product of distinct selected primes dividing L, which is at most λ log B. Thus the denominator in the uniform pinned-cap theorem can be replaced by

    C(λ)=∑_p min(1/b_p,λ) log p − (λ+1/4) log D.

Whenever C(λ)>0, K≥N C(λ)/(S_0+log N). Optimize over λ. The piecewise-linear concave expression has an optimum at λ=0 or λ=1/b_p (if D=1 the function is eventually constant). The previous denominator is exactly the choice λ=1/b_*. The refinement is valid for arbitrary actual selected-prime divisor supports under the physical squared-label budget D, without treating necessary congruence conditions as attained distances.

There is an exact integer positivity test at λ=1/d: choose a common multiple M of 4, d, and every max(d,b_p). Then C(λ)>0 iff

    ∏_p p^(M/max(d,b_p)) > D^(M/d+M/4).

This avoids any numerical-log assumption. For a fixed finite pool one can also enumerate all subsets with product ≤D and maximize the removed harmonic mass; the clipped penalty is an upper bound on this multiplicative knapsack optimum. The finite census uses exact subset products, floating-point log objectives only as diagnostics, and exact integer signs where the common exponent is at most 200000. It does not treat positivity of these diagnostics as proof unless the integer sign test was executed.

In the 17 actual masks, clipping strictly improves the coarse denominator in 17 cases; 0 clipped denominators are positive (vs 0 coarse). The exact integer sign comparisons number 61. The subset-product knapsack diagnostic has 0 positive denominators. No asymptotic construction follows.

The census was corrected to include λ=0 as a candidate (the piecewise-linear optimum is not necessarily at a positive breakpoint). This endpoint is optimal in 8 masks. All positivity conclusions are unchanged.
