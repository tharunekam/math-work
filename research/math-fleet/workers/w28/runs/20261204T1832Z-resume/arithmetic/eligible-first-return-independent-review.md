# Independent review of first-return drift on eligible roots

**Verdict: PASS AS WRITTEN.** Reviewed the original Git blob 801079ec0ead7050bcc019bab60976647564732b in tharunekam/math-work. This is a paper result on convergence of explicitly weighted positive-defect series. It does not prove convergence of the remaining close-edge series or settle Erdős problem 50.

## Eligibility and rational hypotheses

Take positive integers 0<a<b in lowest terms. Positive endpoints have L=bφ(n), raw defect k=L−an>0, A=L/k>1, and W=1/(k log²(2A)). Eligibility uses the *strict* comparison P⁺(n)<A. For a new prime q>P⁺(n), the child has defect k(q−A), so it belongs to the positive tree exactly when q>A. At q=A the child would have defect zero and contributes no node here. For q>A, A′=A(q−1)/(q−A)>A, and q<A′ is equivalent to (q−A)²<A²−A. Thus the upper eligibility endpoint is strict and its equality belongs to the ineligible part. The initial 1 has positive defect and is eligible; all ancestors of positive nodes are positive.

Theorems 1 and 2 themselves concern this positive tree and hold even at an attained rational when the k=0 vertices are omitted as defined. Nonattainment is relevant when connecting convergence to the earlier derivative criterion, which gives a necessary divergence condition at nonattained rational centres. At an attained centre, a fixed exact parent separately excludes a finite two-sided derivative. Neither series equivalence is an equivalence between divergence and the existence of a positive derivative.

## Genuine excursions of unrestricted depth

An ineligible child with q≥5 satisfies q−A≥q/3 and A′/A≤3. For A≥2 use q≥A+√(A²−A)≥(1+1/√2)A; for 1<A<2 use q≥5. The logarithmic weight factor is at most one since A′>A. For an ineligible parent with largest prime p≥5, the resulting ratio of the sum of child potentials to the parent potential is at most
$$
 \frac{9p}{H(p)}\sum_{q>p}\frac{H(q)}{q^2}=O(1/\log p),
 \qquad H(u)=\log\log(3u).
$$
The dyadic estimate is uniform and the absolute contraction by 1/2 is obtained by choosing a sufficiently large absolute prime threshold. No count of ineligible children and no unweighted sum of their W values is required.

An eligible child of an ineligible parent has p<q<2A≤2p, so its weight ratio is at most 1/(q−p). The interval prime bound integrated against u^{-2} gives O(H(p)) for this reciprocal-gap sum. Only parents with A/p>1/2 have any such children, so the W reward at this exit is O(V) with uniform constant. Summing rewards at all wholly ineligible generations costs O(V) by their geometrically decreasing total potentials. The first ineligible step from a large eligible parent has aggregate potential at most 9W A∑_{q>A}H(q)/q²=O(W H(A)/log A). This proves the uniform estimate of Theorem 1 by nonnegative summation, including paths of arbitrarily large finite length. Paths that never return produce no landing weight.

At a fixed small starting node, only finitely many paths can use exclusively primes below the contraction threshold, because they are distinct and strictly increasing. Every such state has finitely many immediate eligible children (q<2A). Its first ineligible jumps with q above the threshold have summable potentials by the same q^{-2} estimate, with finite starting-dependent constants. All subsequent ineligible generations are in the contracting regime. There are also only finitely many eligible starting exceptions with A bounded, since every prime of their squarefree n is smaller than that bound.

## Immediate edges and the constants below one

For u=q−A>0, the exact weight ratio is f_A(u) as in the note; eligible children have u<A. For large A the logarithmic denominator T satisfies −uT′=(A−1)/(A+u−1)≤1 and T>2 on 0<u≤A. This proves 0≤−f_A′≤f_A/u. The interval form of Montgomery–Vaughan, Theorem 2 (1.10), is valid for positive real starting position, any reduced progression modulo d, and interval length u>d. Thus uniformly for A^η≤u≤A at either fixed d=1 or d=6 the leading upper constant is 2/φ(d), since log(u/d)/log u→1 uniformly. For the earlier gap sum use d=1 with u≥2. [Montgomery and Vaughan, *The large sieve*, Mathematika 20 (1973), p. 121](https://doi.org/10.1112/S0025579300004708).

In Stieltjes partial summation, the positive upper-end term is O(1/log A), and the lower-end term can be discarded for an upper bound; a prime exactly at u=A^η costs O(A^{-η}). The derivative estimate and log u=t log A leave the integral (2/φ(d))∫_η^1 dt/[t(2−t)^2], using T(A^t)=(2−t)log A+O(1) uniformly for η≤t≤1. For d=1, η=1/2 the value is 1/3+(log 3)/2<1. For d=6, η=1/10 it is 9/38+(log 19)/4<1. These are uniform upper bounds over real A→∞, sufficient even after adding the o(W) genuine-excursion cost.

## Summing over eligible vertices

Compressing increasing-prime paths gives each noninitial eligible landing one parent. Ordinary edges are precisely genuine excursions or immediate eligible edges with offset at least A^η. All other compressed edges are the immediate close edges with strict offset 0<u<A^η. Beyond a fixed A-threshold the sum of ordinary landing weights is at most ρW with a common ρ<1. Under convergence of the close-edge series, take a constant consisting of its entire sum, the initial weight, and the ordinary exits of the finitely many bounded-A exceptions. For each finite compressed depth the recurrence T_D≤C+ρT_{D−1} gives finiteness and a uniform bound. Monotone convergence over depth accounts for every eligible landing. Conversely, by uniqueness of its parent a close landing appears at most once, giving the other implication by nonnegativity.

At 3/4, a positive endpoint with 3∤k excludes 2, 3 and all primes congruent to 1 modulo 3, forcing every selected prime to be 5 modulo 6. Every ancestor remains positive, with defect 1 modulo 3. The restricted compressed tree therefore contains the full positive ancestry of each of its eligible nodes. Genuine excursions have the unrestricted upper bound, while far immediate edges use only the single reduced class 5 modulo 6. This proves the stated exponent 1/10 for the hereditary subseries only. No contraction is asserted for the omitted close edges: at a landing of raw defect one the factor 1/u can equal the parent's raw defect.
