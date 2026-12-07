# The genuine Euler baseline at the unsoftened integer and prime endpoint

Assume the ordinary totient-ratio CDF has finite positive derivative d at a fixed real 0<x<1. Let 2<γ₀<γ₁ be fixed. Choose 0<a<b<1/γ₁ with b/a≤1.05, and take a fixed k above the high-factorial threshold for [a,b], also satisfying ka>1. Put π_k=exp(−λ)λ^k/k!, λ=log(b/a). Let P tend to infinity through dyads. Take all dyads H=2^i with P^γ₀≤H≤P^γ₁, and any prescribed subset C_P of the integers in [P,2P). For each n in it use all squarefree A with prime factors strictly below n, actual ordinate R_A=φ(A)/A, exactly k prime factors in [H^a,H^b], and

    t=H[R_A(1−1/n)−x] ∈ (1,2].

Set T=H/t, e=An/T. For composite n the candidate ordinate is the indicated real product, not φ(An)/(An). Define its raw weight W=1/(e log²T); for primes it is precisely the genuine Euler weight. Sum all labels with their full multiplicities. Then, uniformly in C_P,

    Σ_{H,n,A} W =
      [x exp(γ) d π_k (γ₀⁻¹−γ₁⁻¹) + o(1)] Σ_{n∈C_P} 1/n,            (1)

where γ is Euler’s constant. The relative statement includes individual integers. For the actual reweighted potential U=(log(An)/log T+1/4)W the right side, multiplied by 1/4, is a lower bound up to the same relative error. No bounded-height hypothesis is needed.

## Exact parent windows and probabilities

The moving-prefix theorem in individual-successor-mesoscopic-filter.md applies to every prescribed integer n in the range, with prime prefix q<n and shift log(n/(n−1)). Its proof uses primality of the prescribed successor only when assigning its own Bernoulli odds. In the window limit the input is instead a deterministic shift O(1/n), together with the prime bits below n. The necessary margin b<log n/log H<1 holds uniformly after shrinking the outer constant margins. In ratio coordinates the signed window statement, tested also against bounded Riemann-integrable functions of t supported in (1,2], is consequently

    H E_{<n}[1_{N_[a,b]=k, 1<t≤2}/t] → d π_k log 2,

uniformly over the indicated n,H. Obtain this test by upper and lower step functions from the individual interval statement. The ratio derivative is d; the additive log-coordinate derivative x d is converted back by its Jacobian.

Write V(n−)=∏_{q<n}(1−1/q). The exact parent atom is V(n−)/φ(A). Since on the indicated window R_A=x+O_x(1/P) and W=H/[Ant log²(H/t)], the sum at one integer and one H equals

    [x exp(γ) d π_k log 2+o(1)] (log P)/[n log²H].

Here Mertens gives 1/V(n−)∼exp(γ)log P uniformly. Finally Σ_H (log H)⁻²∼(γ₀⁻¹−γ₁⁻¹)/[(log 2)log P]. All terms are nonnegative; the individual uniform error proves (1) even for sparse C_P.

For Q_A=R_A/(R_A−x)=1+x/(R_A−x), the offset is exactly δ=n−Q_A=nT_A/T with T_A=1/(R_A−x). On these hits T_A∼n/x and δ is positive, O_x(P^(2−γ₀)) and bounded below by a constant times P^(2−γ₁). Thus n=floor(Q_A)+1 for sufficiently large P. The disjoint H shells count any fixed (A,n) at most once. Also e=e_Aδ≥H^(ka−1)n, and the arithmetic lower cutoff δ≥a_x/[e_A log(4AT_A)] is automatic. The identity e=e_Aδ holds for the synthetic integer candidate and is the exact totient defect for every actual prime.

## The prime and composite contributions

For all integers the harmonic sum in (1) tends to log 2, and for actual primes it is asymptotic to (log 2)/log P. Thus the original integer-candidate mass multiplied by log P grows at least linearly in log P on every dyad once the parent height is unrestricted. This growth occurs on an actual parent sector where the raw exhaustively weighted prime fraction is (1+o(1))/log P.

There is a concrete obstruction to any test using finitely many residue moduli. Let z=(log P)/4 and M the product of primes up to z. The ordinary prime number theorem gives M≤P^(1/3) for large P. Counting complete blocks modulo M and partial summation give Σ_{P≤n<2P,(n,M)=1}1/n=(log 2)φ(M)/M+O(M/P). After removing the primes, the harmonic sum of the remaining composites is asymptotic to (log 2)exp(−γ)/log log P. The raw endpoint mass of these entirely composite nearest integers exceeds the actual prime mass by a factor asymptotic to exp(−γ)log P/log log P. All these composites pass the prime sieve through z. Their normalized raw residue distributions have all subsequential profinite limits supported on the units after division by their own mass. This conclusion uses actual squarefree Euler parents, exact 1/δ, and correct odds. It gives no erroneous primality assignment.

For an actual retained prime edge, the true kernel ratio k_A(n)=U_An/U_A is ≫_{x,γ₀,γ₁}P^(γ₀−2): its log shrinkage factor log T_A/log T is bounded away from zero, and its rational weight factor is bounded below uniformly in the true parent log-height. The entire short continuous prime model J_A is O_x(1), uniformly in that height, by the established integral change of variables (extend the lower cutoff towards zero). Each parent has at most one such nearest prime. Its positive-part short signed excess is therefore at least (1−o(1))U_An on the selected prime edges. After summing P≤X we obtain a lower bound of order log log X from these genuinely prime, extremely close alignments alone. This does not establish the required positive fraction of the total if the height-weighted potential grows faster than log log X. Nor does a large positive part here demonstrate an excess after signed averaging over *all* parents.

## Height and the unsmoothed sector

For every ε>0, the raw left side of (1) retains a fraction at least 1−ε under the uniform cap

    A ≤ P^{C_ε (log P/log log P)^(2/3)}.

Indeed the proof of the individual-successor bound, which again uses only the deterministic O(1/n) shift, bounds H times the window probability with cubic sum Σ_{q|A}(log q/log H)^3>M and rank at most 2 log H/log log H by O(exp(−cM)), uniformly in n. The unconditioned rank tail above that cutoff is H^(−2+o(1)). Choose the fixed M so that the discarded probability after multiplication by H is at most ε times a sufficiently small constant multiple of dπ_k. On the retained set Hölder bounds log A/log H by M^(1/3)(2 log H/log log H)^(2/3). On 1<t≤2 the raw test weight in probability coordinates varies within a bounded ratio. This proves the cap assertion.

The explicit high-count choice ka>1 already forces A>H, above the near-critical regime A=P^(1+o(1)) in these boxes. It is essential that an upper exponent can grow. For any prescribed finite C, increasing the fixed k until γ₀ka>C forces *all* the parents in this baseline above P^C. No lower bound for the same phenomenon inside a fixed height cap follows. In particular (1) resolves the status of the unbounded-height all-integer alternative and explains why merely imposing ever larger fixed residue sieves on that statistic cannot close the prize question. The finite-height, insufficiently smoothed, near-critical contribution remains distinct.
