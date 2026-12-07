# Logarithmic density for a coherent sieve with square-height lifts

Use the notation of MovingCenters.md and PolynomialHeight.md. Assume the moduli are coherent, let c_j be an exact signed lift through 2^j, put β equal to the limiting periodic deleted density and δ=1−β, and suppose γ=max(1,limsup log₂(2+|c_j|)/j) is finite. Subject to the two analytic inputs below, the lower logarithmic density of the survivors is at least

    δ min(1,2/γ).

Consequently their logarithmic density exists and equals δ whenever γ≤2. No estimate for systems of arbitrary CRT height follows.

## Analytic inputs

1. For an interval I of H consecutive integers and a coherently centered finite family, let F_q denote the full cell of points hit first by modulus q in increasing order, and e_q its Haar measure. For a selected collection of these cells of total Haar measure τ and any fixed 0<a≤1/2, the proportion of I in the selected cells with q≤H^{1−a} is at most f_a(τ), where f_a(t)→0 as t↓0. In particular the bound holds for the entire union of a family whose largest modulus is ≤H^{1−a}. The estimate is uniform in the integer shift and interval location. A detailed proof using a translated smooth-part estimate and an upper bound sieve is given in the [coherent power cutoff note, equations (1)–(7)](https://erdosproblems.ai/wiki/research/erdos_25/coherent_power_cutoff). We use this published project lemma as a mathematical input; this note does not certify it in Lean.

2. Ford’s divisor-interval theorem yields a function g(u)→0 as u↓0 such that the natural density of integers divisible by an integer in (T,T^{1+u}] is at most g(u) for T→∞, uniformly when 2T≤T^{1+u}≤T². Indeed his Theorem 1(v), applied first to an arbitrarily long initial counting interval and then letting its length tend to infinity, gives O(u^d/(log(2/u))^{3/2}), with an absolute d>0. The arithmetic progression union in question is finite and periodic. We only need the global density bound here, not a short-interval version of Ford's theorem. [Kevin Ford, *The distribution of integers with a divisor in a given interval*, Annals of Mathematics 168 (2008), 367–433](https://annals.math.princeton.edu/2008/168-2/p01).

## Complementary divisors on one physical window

Fix 0<κ<1/10 and 0<η<κ/4. Write I=(Y,2Y] and suppose the prefix D∩[1,2Y] has a center c with

    Y^{1+κ} ≤ |c| ≤ Y^{2−κ}.                                         (1)

For n∈I and Y large, |c|/2≤|n−c|≤2|c|. If n belongs to the activated q-class for some Y^{1−η}<q≤2Y, then the positive integer t=|n−c|/q divides n−c and lies between |c|/(4Y) and 2|c|/Y^{1−η}. Take T=|c|/(8Y). Uniformly in (1), T→∞, and the upper bound on t is ≤T^{1+3η/κ} for sufficiently large Y. This follows from log(T)≥κ log Y−log 8 and the ratio of upper to lower endpoints being 16Y^η. Also t≤2Y^{1−κ+η}≤Y^{1−κ/2} for large Y.

Enlarge the family to **all** integer t in the indicated complementary interval, with common center c. For fixed η sufficiently small the zero-residue footprint τ of this entire family is at most g(3η/κ) by input 2; translation preserves the footprint. Apply input 1 with a=κ/2 and all its cells selected. This bounds the proportion of I experiencing any such large-q hit by f_{κ/2}(g(3η/κ)). This tends to zero as η↓0 for fixed κ. No multiplicity estimate for the map n↦t is needed.

For the original family, fix a finite initial prefix through K. Its activated union has weighted mass β_K log 2+o_K(1) on every dyadic interval, by its eventual periodicity. A selected n missed by that prefix and first killed by q≤Y^{1−η} belongs to a full first-kill cell beyond K. Indeed any smaller covering modulus is then active at n, so the least covering modulus is the first active one. Those cells have total Haar measure at most β−β_K; input 1 with a=η bounds their proportion by f_η(β−β_K). The harmonic weight of any subset of I is at most its proportion, since every n∈I exceeds Y. Therefore on all windows (1), uniformly in the center,

    H_B(I) ≤ β log 2 + o_K(1) + f_η(β−β_K) + f_{κ/2}(g(3η/κ)).

First send Y→∞, then K→∞, then η↓0. This proves the required dyadic upper bound β log 2+o(1) for fixed κ. Using the larger interval with 3η/κ is legitimate with 3η/κ<1, and for each fixed η its ratio eventually exceeds 2.

## The other windows

Write Y=2^{j−1}. A change at index k means c_k≠c_{k−1}. Fix b>2γ+4. If a change occurs at some k∈(j,bj], the period L=lcm(D∩[1,2^j]) divides the nonzero c_k−c_{k−1} and satisfies L≤2^{O_{b,γ}(j)}. This yields the desired uniform local bound even for the **completed** union. Its indicator is

    ∑_{d|L} b_d 1_{d|n−c_j},  b_d=∑_{h|d} μ(d/h) 1_{h∈M},

by ordinary Möbius inversion applied to gcd(n−c_j,L). Thus |b_d|≤τ(L), and ∑_{d|L}|b_d|≤τ(L)²=2^{o(j)}. A single residue's discrepancy from its density on every initial subinterval of I is at most 1. Partial summation bounds its harmonic discrepancy on I by 2/Y. Summation gives H_B(I)≤β log 2+o(1). An empty family is immediate.

We may therefore assume the most recent change k≤j is followed by no change through bj. During this constant phase write A=log₂(max(2,|c_k|)). Distinct changes k associated to any such surviving index grow by a factor greater than b: the next change after k is greater than bj≥bk. The initial constant segment contributes finitely many transition indices, or has fixed height forever and causes no difficulty.

If A < (1−κ)(j−1), the physical shift is o(Y); the finite variation comparison proves H_B(I)≤H_M(I)+o(1). Replacing H_M(I) by β log 2 over an arbitrary selection of these windows costs o(J) up to index J. Indeed each fixed finite multiples prefix has harmonic mass β_K log 2+o(1) on *every* I_j, so liminf H_M(I_j)≥β log 2. The mean of these masses tends to β log 2 by Davenport–Erdős. It follows that the Cesàro mean of |H_M(I_j)−β log 2| tends to zero.

If (1+κ)(j−1)≤A≤(2−κ)(j−1), use the complementary-divisor estimate above. Apart from changes already handled, windows left unestimated are therefore of two kinds:

* In the transition band (1−κ)(j−1)≤A≤(1+κ)(j−1), a fixed phase accounts for O(κ A+1) indices. Since A≤(γ+1)k for large k and the represented k grow by a factor greater than b, their upper density is O_γ(κ).
* When A>(2−κ)(j−1), fix λ>max(1,γ/(2−κ)). Then each such phase accounts only for k≤j<λk once k is large. Up to cutoff J these indices have upper density at most 1−1/λ+(λ−1)/(b−1). To see this, bound the earlier represented phases by (λ−1)∑_{k<k_*}k+O(log J)≤(λ−1)k_*/(b−1)+O(log J). For the last represented phase k_*, its portion up to J has size ≤min(J−k_*+1,(λ−1)k_*+1)≤(1−1/λ)J+O(1).

On unestimated indices the full unit interval harmonic mass is ≤log 2+O(2^{-j}), so the possible excess over β log 2 costs at most δ log 2+O(2^{-j}) per index. Sum, let b→∞, then take κ↓0 and λ↓max(1,γ/2). The asserted lower bound follows. The complementary upper bound δ on the survivor upper density follows directly from finite-prefix inclusion and periodicity. All estimates concern a system with one fixed set of moduli. They do not control unrestricted heights.
