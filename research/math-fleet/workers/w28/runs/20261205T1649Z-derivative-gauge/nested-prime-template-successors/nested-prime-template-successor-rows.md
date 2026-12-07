# Genuine successor weight near the nested prefixes of any prime set

Suppose the ordinary totient-ratio law has bounded upper symmetric density at an interior real x. Take any set S of primes, finite or infinite. For each genuine squarefree parent A let y=P⁺(A), S_y=∏_{r∈S,r≤y}r and

    D_S(A)=∏_{r∈supp(A)△supp(S_y)} r.

Write R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹ and q=Q_A=1+xT_A. Fix 0≤α<1/2. Uniformly over all choices of S, the total weight of *all true ordered children* m=Ap with p>y prime, 0<v=p−q≤T_A, T_m≤X, q beyond a fixed sufficiently large starting value and D_S(A)≤q^α obeys

    Σ U_m ≪_{x,α} 1+log log log X.                                    (1)

Here U_m=(log m/log T_m+1/4)T_m/(m log²T_m). The same estimate holds for each fixed polynomial weight V_k(m)=(log m/log T_m)^k T_m/(m log²T_m), k≥0 integer, with a constant depending also on k. The terms with v≥1 even have finite total over all child horizons, uniformly in S. All subunit offsets keep their true weight, without any lower clipping.

A set S may be selected after the centre, the horizon or the entire pool of candidates is known. The constant in (1) does not depend on this choice. Thus M sets at one horizon capture at most O(M(1+log log log X)) of the complete discrete U sum. A discrete subtotal of size ≫log log X requires Ω(log log X/(1+log log log X)) such sets to cover it. At a candidate positive derivative the root signed lower bounds are of this size or greater, so a smaller list furnishes a negligible part even before any continuous prediction is subtracted. This also holds for the fixed moments preceding original-U layer-cake transfer. It does not impose a positive lower size on the selected escaping U-tail by itself.

## Separating distinct parents

For squarefree labels use d(A,B)=log∏_{r∈supp(A)△supp(B)}r. This weighted symmetric-difference distance satisfies the triangle inequality. After cancelling common factors, two distinct Euler ratios R_A,R_B≥x have

    |R_A−R_B| ≥ x exp(−d(A,B)).

The remaining fractions have denominators whose product is exp d(A,B); distinctness follows from the largest differing prime. Choose d>0 small with 2α(1+d)+d<1. Partition ℓ=log q into blocks [L,(1+d)L), with geometrically increasing L. In one such block partition t=log S_y into [i dL,(i+1)dL), i≥0. If A and B have their pairs (ℓ,t) in the same cell, their two template prefixes are nested, so that their mutual distance is the *difference* of their t values, at most dL. Hence

    d(A,B) ≤ [2α(1+d)+d]L.

Their Euler ordinates both lie between x and x+O_x(exp(−L)), contradicting the gap for large L. Thus each cell contains at most one parent. This remains valid when S has arbitrarily long gaps, when the two largest primes are different, and when selected primes are both inserted and removed relative to the template.

## Charging the complete outgoing rows

Use the individual cylinder and true row estimates proved in omitted-primorial-successor-rows.md (blob 875753f5af56c5139f16110d126b74f313790aa6). They give log A≥ℓ−O_x(log ℓ), V_k(n)≪_{x,k}1/log(2n) when T_n is large, at most one prime in 0<v<1, and

    Σ_{1≤v≤T_A} V_k(Ap) ≪_{x,k} (1+log ℓ)V_k(A).

For every parent in the cell, |log A−t|≤α(1+d)L. In the O_{α,d}(1) initial cells with i dL≤4(1+d)L the row with v≥1 is consequently O_{x,k,d}((1+log L)/L) in total. In each later cell, log A≥i dL−α(1+d)L and log T_A=ℓ+O_x(1). Hence V_k(A)≪_{x,k,d}exp(−i dL/3), increasing the fixed start L if needed. There is only one parent per cell. These later rows cost O(exp(−c_d L)) after summation, even if the horizon restriction is dropped. Summing over geometrically increasing L proves absolute convergence for v≥1.

For v<1 the unique true child of a qualifying parent has p<q+1 and T_m≥p. Hence ℓ≤log X and y<p<exp((1+d)L)+1. In particular t≤θ(y)≪ exp((1+d)L), uniformly in S. Write Z=log X. In every cell, log m=log A+log p=t+O_{x,α,d}(L) and log m≫_{x,d}max(L,i dL). The individual cylinder bound therefore charges the child by O(1/max(L,i dL)). For t>6(1+d)(Z+1), the child horizon itself improves this to O_{x,k,d}(exp(−t/3)): use V_k(m)=exp(log T_m−log m)(log m)^k/(log T_m)^(k+2), L≤log T_m≤Z, and the displayed estimate on log m. Cells crossing this cutoff can be included among the former cells. Exponentially decreasing errors summed over all cells and L are bounded.

Consequently the total subunit weight in one L-block equals at most

    O_{x,k,α}((1+min(L,log(2+Z)))/L).

Indeed the cells contributing the harmonic estimate stop by i dL≪min(exp((1+d)L),Z+L+1), and the remaining cells have the exponentially small bound. For L≤log(2+Z) this costs O(1) per block, over O(1+log log(2+Z)) geometrically increasing blocks. The sum over L>log(2+Z) is O(1) by the geometric progression. Since log log(2+log X)=log log log X+O(1) for large X, (1) follows.

The earlier full-dimension-critical-short-parents.md constructs actual centres and nested paths supporting a large contribution while violating the cylinder condition of finite upper density. Statement (1) treats any centre satisfying that necessary condition, any path chosen for that centre, and every multiplicative symmetric-difference neighbourhood of the displayed radius. General Euler configurations need not belong to a small collection of these neighbourhoods. The possible signed contribution from them remains open.
