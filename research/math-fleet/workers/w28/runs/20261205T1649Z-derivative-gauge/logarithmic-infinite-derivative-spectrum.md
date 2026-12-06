# A logarithmic size spectrum for infinite totient derivatives

For B≥0 put G_B(h)=h exp(B(log log(1/h))²) at small h. In every open interior interval there is a compact set E on which both μ((x,x+h])/G_B(h) and μ([x−h,x))/G_B(h) tend uniformly to infinity. For every A>B+1/(2 log 2), the G_A-Hausdorff measure of E is infinite. Thus F′=+∞ on E. At B=0 the same construction makes both one-sided densities grow faster than every fixed power of log(1/h). The argument refines joint-local-dimension-spectrum.md.

## Prime choices

Begin with a squarefree Euler ratio in the chosen interval. Finite Euler ratios are dense by taking sufficiently small consecutive logarithmic Euler jumps with divergent sum. Subsequent ratios remain inside the interval and bounded below by a fixed c>0 on choosing L₁ sufficiently large. Choose a large fixed C depending on c, and set

    L_(j+1)=2L_j+C+√j+2B(log 2)²j,   P_j=exp(L_j).

Write S_j=Σ_{i≤j}L_i and Δ_j=2L_j−S_j. Then log L_j=j log 2+O(1) since L_j/2^j stays bounded above and away from zero. The identity Δ_(j+1)−Δ_j=C+√j+2B(log 2)²j gives

    Δ_j=B(log 2)²j²+(2/3)j^(3/2)+O(j).

At each P=P_j and L=log P, consider the primes in [P,2P]. For every dyadic D∈[L⁴,P] partition the band into cells of length D (clipping the last cell). Remove the first and last ceil(D/L⁴) primes of each cell. Altogether this removes O(P/L³) primes: at one length the removal bound is O((P/D+1)(D/L⁴+1)), summable over O(L) dyadic lengths using the geometric sum of D⁻¹. The ordinary PNT leaves ≫P/L eligible choices. Each retained p has at least D/L⁴ original primes to each side within D at every stated length. Those neighbors need not be eligible for further branching.

Independently choose one eligible prime p_j in each band. For m_j equal to the seed times their product up to level j, let r_j=φ(m_j)/m_j and x its limiting ratio. Then log m_j≤S_j+j log 2+O(1); r_j−x lies between r_j/(2P_(j+1)) and 2r_j/P_(j+1). A first splitting at level i moves the anchor by at least c/(4P_i²), whereas the combined subsequent displacements are at most 4/P_(i+1). Choose C so the latter is smaller than c/(8P_i²) always.

## Every radius

Set K=32 and take K/P_(j+1)≤h≤K/P_j. Prescribing a complete mask of product m through Z=P_(j+1)² has mass ≫1/(m log Z). The independent remaining tail decreases the ratio by at most c/(10P_(j+1)) with probability tending to one by Markov. The mask m_j gives right-hand mass, while adding one prime between P_(j+1)/8 and P_(j+1)/4 gives left-hand mass at x on disjoint cylinders with summed insertion odds ≫1/L_(j+1). Both sides therefore carry ≫1/[m_j L_(j+1)²].

When hP_j²≥512 L_j⁴, choose dyadic D between hP_j²/256 and hP_j²/128. This lies in [L_j⁴,P_j]. Replacing p_j by a neighboring original-band prime at distance ≤D moves the anchor by at most h/128 and at least c/(4P_j²). The lower bound dominates the displacement of x and the controlled tail, by the choice of C. Thus on each side we obtain ≫hP_j²/L_j⁴ disjoint cylinders of denominator ≤2m_j. Combining the large and small ranges of hP_j² yields, on each side,

    μ(window)/h ≫ P_j²/[m_j L_j⁴ L_(j+1)²] ≥ exp(Δ_j−O(j)).

Throughout the radius range log log(1/h)=j log 2+O(1). The positive j^(3/2) surplus proves the claimed uniform divergence beyond G_B.

## Size of the compact set

Give the eligible choices independent uniform weights, yielding a probability ν on the image E, compact by uniform convergence of the ordered products. The number N_j of level-j words has log N_j≥S_j−Σ_{i≤j} log L_i−O(j). A ball of radius h in the same range meets at most O(1) level-(j−1) cells by first-splitting separation. Within a cell, level-j anchors are spaced at least c/(4P_j²); all their tails have diameter O(1/P_(j+1)). Consequently ν(ball)≪(1+hP_j²)/N_j.

Setting T=log(1/h), we have T≤L_(j+1)+O(1)=2L_j+O(j). This gives

    log(ν(ball)/h) ≤ Δ_j+Σ_{i≤j}log L_i+O(j)
                    ≤ [B+1/(2 log 2)](log T)²+O(j^(3/2)).

Here Σ_{i≤j}log L_i=(log 2)j²/2+O(j). For every A>B+1/(2 log 2), the ratios ν(ball)/G_A(h) tend uniformly to zero. Covering E by small intervals must therefore cost arbitrarily much in gauge G_A, since ν(E)=1. The finite-positive-derivative question remains open.
## Upper gauge for the same scale of densities

For fixed B≥0, the set where liminf μ([x−h,x+h])/G_B(h)>0 is σ-finite for the bigger gauge G_B(h)log(1/h). The infinite-liminf set is null for that gauge. To verify this extension of one-sided-critical-hausdorff-gauge.md, fix A>B and A>0 and exclude the approximants within radius q_d=d⁻¹ exp(−A(log log(3d))²) of r_d infinitely often, as well as the countably many attained ratios. Their G_B(h)log(1/h) cost is summable: with T=log d, log(1/q_d)=T+A(log(T+O(1)))² and log log(1/q_d)=log T+O((log T)²/T), so the series is bounded by Σ_d d⁻¹(log d)exp(−(A−B+o(1))(log log d)²). The remaining centres belong to the separation classes |x−r_d|≥q_d/n.

The mass of an h-neighborhood of such a class is O_n(1/log(1/h)). In the good dyadic prime bins of the earlier proof and with previous product d<√(1/h), the separation implies p/log(2p)≪_n d exp(A(log log(3d))²). Thus p≤C_n d exp(C_A(log log(3d))²). For the last-bad-bin restart with initial product a, use the dense-prefix estimate for this enlarged threshold. Here are its details. In dense-prefix-stopping.md write T=log(2a), L=log X, and f(u)=(log(2+u))². The allowed prime satisfies log p≤log d+T+C f(T+log d)+O(1) for the relative running product d. The stopped martingale log product minus Σ_{p scanned} log p/(p−1) has value at least −T−C f(T+log d)−O(1) on failure, and at least (L−T−C f(T+L))/2−O(1) at the first crossing of X. This latter bound follows by averaging the pre-crossing log d and L−log p. If L exceeds a sufficiently large constant times T the crossing value is at least L/4, since f(u)=o(u); otherwise the final claim is trivial.

Expectation zero first gives the rough probability bound p(u)≪min(1,[T+f(T+u)]/u) for crossing exp(u). On failed histories with terminal log product U, the event U≥u implies an earlier crossing of exp(u). Consequently E f(T+U)≤ f(T)+∫₀^∞ f′(T+u)p(u)du, taking U=0 on successful paths. The integral up to T is at most f(2T)−f(T). From T to infinity it is O(∫_T^∞ log(2+u)[T+log²(2+u)]du/u²)=O(T), uniformly for T≥log 4. Since f(T)=O(T), the failure deficit has expectation O(T), giving refined crossing probability O(T/L). The geometric-valuation comparison, omitted-prime restart and summation over exceptional bins now proceed as in the original fixed-power proof. The final product cutoff can be H³ by the unconditional tail bound. The fixed-scale packing and increasing-union argument in one-sided-critical-hausdorff-gauge.md then give the stated σ-finiteness and nullity.

