# A flat spatial derivative with a nonstationary critical prime and divergent signed endpoint excess

Fix any 0<x<1. The following probability model has an ordinary finite positive derivative at x and keeps genuine primes, squarefree integer labels, and exact ordinary cylinder weights at the stated cutoffs. Its spatially nonstationary critical component persists at every sufficiently fine scale. Its near-critical labels have positive logarithmically divergent discrete-minus-continuous short-successor excess. The relaxed conditions are the assigned ordinate of a parent, the restriction to a selected disjoint family of cylinders, and using the retained prefix rather than its infinite tail. Thus this is a counterexample to a tangent-only stationarity inference, with arithmetic weights. It is not a totient-law derivative example.

## Genuine disjoint cylinders

Set δ=1/4 and c=8/x. There are distinct primes p_j≡1 modulo 4 such that p_j/exp(√(2j))→1, and open intervals (p_j−D_j,p_j+D_j), D_j→∞, contain precisely the prime p_j. Here j starts sufficiently large. For each fixed nonzero integer k the primes p with p+k also prime have relative density zero among the primes. Indeed apply the prime number theorem for the reduced residue classes modulo a fixed primorial M. In addition to p being reduced, avoid −k at each prime ℓ|M, ℓ∤k. The relative proportion is at most the finite product of 1−1/(ℓ−1); for odd k parity already suffices. The product tends to zero as M grows. This controls all 0<|k|≤D for fixed D, including possible small exceptional primes. For every fixed D, a fixed relative interval around t then contains asymptotically a positive multiple of t/log t primes in class 1 modulo 4 avoiding all these neighbours. Choose D_j→∞ and the relative interval width tending to zero by diagonalization, slowly enough that more than j primes are available at t=exp(√(2j)). This gives distinct choices without any prime-gap conjecture. The ordinary prime number theorem in fixed progressions suffices throughout. [Fixed-modulus prime number theorem](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)

There are distinct squarefree parent labels A_j⁺∼c p_j and A_j⁻∼c p_j/3 with each R_A=φ(A)/A tending to x. Their largest factors are p_j^(1/3+o(1)). For details take successive products B_i of primes 1 modulo 4 with R_B decreasing to x. Strict greedy approximation using the divergent sum of −log(1−1/q) over that progression and the vanishing individual terms gives such products. Choose B=B_{i(j)} so slowly that B=p_j^o(1) and i(j)→∞. Attach three distinct primes 3 modulo 4, each asymptotic to (c p_j/B)^(1/3) for the plus label, and to (c p_j/(3B))^(1/3) for the minus label. For every fixed small relative width there are ≫p_j^(1/3+o(1))/log p_j candidates by the fixed-modulus prime number theorem. Their number of triples exceeds 2j, so select triple labels distinct across all signs and j, shrinking the relative width diagonally. The claimed size and ratio follow. Each A has exactly three prime factors 3 modulo 4. The only possible appended prime is 1 modulo 4.

Use the ordinary independent Euler bits of means 1/q. For each A=A_j^σ retain the two cylinder events where the selected primes up to p_j² are exactly those dividing A or Ap_j. Equivalently leave all prime choices in the growing window (p_j−D_j,p_j+D_j) free and fix the other prefix bits. Every actual prime in that window has been kept. The cylinders are pairwise disjoint even at different cutoffs: the smaller cutoff fixes all three characteristic primes of its parent to be present, and the larger cutoff admits three such primes, precisely its own distinct triple. For a common parent the two choices differ at p_j. All suffix bits beyond the particular cutoff remain free.

Condition the ordinary law on the union of these cylinders, of probability Z>0. For m=A or Ap_j its exact mass is

    V(p_j²)/[Z φ(m)],       V(z)=∏_{q≤z}(1−1/q).

Thus the full multiplicities and relative weight 1/(p_j−1) of the two choices are retained. Define their observable by assigning parent ordinates

    r_j⁺ = x(p_j−δ)/(p_j−δ−1),       r_j⁻ = x(1−1/p_j),

and multiplying that assigned ordinate by 1−1/p_j on the marked cylinder. All ordinates belong to (0,1) after increasing the starting j. The assigned and actual parent ordinates differ by o(1). No identification at the finer 1/p_j scale is asserted; this is the crucial arithmetic freedom in the model.

## The ordinary derivative and all translated critical windows

Put κ=e^(−γ)/(2Zxc). By Mertens and the genuine parent ratios just proved, the unmarked plus mass is asymptotic to κ/(p_j log p_j), and the unmarked minus mass is asymptotic to three times this. The marked mass is always exactly the corresponding unmarked mass divided by p_j−1. For a=1,2 the chosen index law gives

    Σ_{p_j>T} 1/[p_j^a log p_j] ∼ 1/(a T^a).

Indeed at t_j=exp(√(2j)) the sum and its decreasing integral are asymptotic: the boundary summand is o(T^(−a)), and dj=(log t)dt/t. The relative approximation p_j/t_j→1 gives the same result by upper and lower threshold squeezes. The same argument gives vague convergence Q² Σ_j (p_j² log p_j)⁻¹ δ_{p_j/Q} to dv/v³ away from 0.

The unmarked plus displacement is x/(p_j−δ−1)∼x/p_j. The marked plus displacement is exactly xδ/[p_j(p_j−δ−1)]∼x/(4p_j²). Their right derivatives at x are κ/x and 2κ/x respectively. The unmarked minus displacement is −x/p_j, giving left derivative 3κ/x, and the marked minus displacement is −2x/p_j+O_x(p_j⁻²), with left derivative zero. The ordinary two-sided derivative is therefore d=3κ/x. In particular for every bounded s,t the normalized increment from x+h s to x+h(s+t) tends to d t uniformly on compact sets of (s,t), through all real h↓0. The subleading freedom of subsequential slopes does not enter.

Define the critical mark to be any selected actual prime q with v=q/Q in a fixed compact subinterval of (0,∞), and t=Q²(observable−x). The joint locally finite measure, normalized by Q², converges through every Q→∞ to

    κ (dv/v³) δ_{t=x/(4v²)}.                                        (1)

The marked plus cylinders give this by their exact displacements and the preceding vague convergence. To check every other selected prime, take |t|≤C. On an unmarked cylinder the index p_j is ≫Q²; on a marked minus cylinder it is also ≫Q², so these indices themselves are outside the critical band. On any plus marked hit p_j≫Q. A base prime in a compact q/Q band in any of these cases requires p_j≥Q^(3−o(1)) by the p_j^(1/3+o(1)) bound on the largest base prime. The total normalized mass of all cylinders with such large indices is o(1) by the a=1 tail bound. This also holds when counting the marks: the three new base primes are the only possible ones for p_j≤Q^4, since all B primes are p_j^o(1). For larger p_j the number of base factors is O(log p_j); the resulting weighted tail is O(Q² log Q/Q⁴)=o(1). The cutoff p_j² of any fine hit is ≫Q², so its unconstrained suffix cannot supply another prime on a fixed q/Q band. These arguments justify (1) for actual mark counts, not only the existence of one distinguished point.

For each fixed 0<a<b the spatial marginal of (1) on a≤v≤b is (2κ/x) times Lebesgue measure restricted to [x/(4b²), x/(4a²)]. It has zero upper Banach density, despite contributing exactly two thirds of the flat full density on the interior of this interval. Its joint measure obeys the natural dilation rule (t,v)↦(λt,v/√λ), with mass rescaled by λ. A translated spatial window sees precisely the translate of this nonconstant component, while the combined tangent remains d times Lebesgue measure. This gives the same compatibility for all nearby rescaled centres and all bounded windows at once. For a spatial interval of length w, its conditional mark density is at most κ/(d w v³)=x/(3w v³), within the sharper prime-wheel upper bound x C(wv²/x)/(w v³). The complementary tangent makes up the two-sided slope exactly.

## The borderline successor weight

Use the assigned r in the real-centre definitions e_m=m(r_m−x), T_m=1/(r_m−x) and U_m=(log m/log T_m+1/4)/(e_m log²T_m) on the positive side. At a plus source Q_A=r_A/(r_A−x)=p_j−1/4, T_A∼p_j/x, e_A→cx=8. At its marked child T_Ap∼4p_j²/x and e_Ap=e_A/4→2. Thus the child denominator is asymptotic to twice its accuracy, its largest prime is on the square-root scale, and the necessary individual cylinder separation holds. It also holds on the negative side for the analogous absolute defects, since the unmarked minus defect has constant nonzero magnitude and the marked minus defect grows. Every source prime factor is below the terminal fourth-root cutoff with fixed exponent margin.

Keep the entire real-centre continuous comparison J_A of real-successor-prime-excess.md, from a fixed positive multiple of 1/[e_A log(4AT_A)] to T_A^(4/7), and sum the discrete kernel over all admissible actual larger primes for K_A as there. The positive offset δ=1/4 occurs for every selected plus parent. It contributes k_A(p_j)=U_Ap/U_A→1, by log T_A/log T_Ap→1/2 and e_Ap=e_A/4. The model integral has limit

    J_A → ∫_(1/2)^(7/10) (1/4+2u)/(5/4) du = 29/125.

Indeed u=log T_A/log(p T_A/(p−Q_A)) has endpoints tending to the displayed endpoints, log p=log T_A+O_x(1) and (p−Q_A)/p=o(1) uniformly on the integration range; the derivative is du/dlog(p−Q_A)=u²(1−(p−Q_A)/p)/log T_A. Hence even the single represented actual-prime edge beats the entire 2.1-fold continuous model asymptotically by 641/1250. Every additional prime in the full short interval can only increase the discrete sum; the claim does not treat unrepresented siblings as atoms of the mixed probability law.

Finally U_A∼5/[32(log p_j)²], and Σ_{p_j≤X}1/(log p_j)²∼log log X directly from the index law. Consequently summing over all represented plus parents with T_A≤X gives

    liminf [Σ U_A (K_A−2.1 J_A)_+] / log log X ≥ (5/32)(641/1250)>0.

The same lower bound uses only the designated discrete edge and the complete model integral. Restricting to T_Ap≤X gives the same coefficient since it replaces log log X by log log X+O(1). The genuine squarefree weights have not been replaced by equal weights, and the contribution spans asymptotically logarithmically many distinct parent and prime locations per dyad in aggregate. The obstruction still to be proved for the actual distribution must use more than translation and dilation compatibility, the endpoint weight and the local prime pattern. In particular the assigned alignment Q_A=p_j−1/4 has not been derived from the true numerator φ(A).
