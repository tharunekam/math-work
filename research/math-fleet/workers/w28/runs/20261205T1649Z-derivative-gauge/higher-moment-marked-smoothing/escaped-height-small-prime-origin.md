# High terminal height must be built by primes of vanishing relative logarithm

Assume the second-moment escape branch M(X)=S₂(X)/S₀(X)→∞ of second-moment-signed-height-dichotomy.md. Its original-U high-tail conclusion can be imposed simultaneously with this additional property. For each fixed α>0 there is a finite N_α such that all but a vanishing proportion of the selected tail has fewer than N_α prime divisors at least T_m^α. In a diagonal choice α_X→0, a proportion tending to one of that tail has

    Σ_(p|m, p≥T_m^α_X) log p = o(log m).                              (1)

The high-tail result still keeps its subpower final offset, the two-prime exclusions, the rare-parent alternative, and the comparison to the complete continuous model. This assertion is relative to the selected high terminal subtotal. It yields no unconditional bound on that subtotal as a fraction of S_U.

The earlier negative-power-successor-shells.md already proves an absolute discrete/continuous comparison for the original linear height weight with many comparable top marks, or a lower smoothing band. Its growing-count proof uses reciprocal falling-factorial normalization. Here a positive upper comparison to the *full unordered* continuous model controls every fixed polynomial height moment. Its multiplicity constant is independent of the moment degree, which permits the high-tail localization.

## Positive comparison for an arbitrary fixed polynomial moment

Let V_k=r^k W be the polynomial moment of the height dichotomy, k≥3 fixed. Fix 0<a<b<1 with b/a<1.05, and a smooth function 0≤χ≤1 compactly supported in (a,b). Use χ_H(l)=χ(log l/log H). Fix b<c<1. On a dyadic terminal shell H<T_m≤2H consider all true ordered children whose largest prime p≤H^c and whose remaining distinct marked primes obey

    Σ_(l|m, l≠p) χ_H(l) ≥ 2J.                                        (2)

For a sufficiently large fixed J=J(a,b), their aggregate V_k weight through the child horizon X is at most

    C_(x,a,b,c,χ,J) J_full,k(X) + O_(x,a,b,c,χ,J,k)(1).               (3)

The constant multiplying the full continuous model does not depend on k. All constants are for the fixed centre x. A height-dependent error cutoff for fixed k is harmless.

### A bounded restoration coefficient

Choose an ordered tuple of J marked primes other than p, with weights w_i=χ_H(l_i). After deleting those primes and p, let R be the residual squarefree pattern, s_R=Σ_(l|R)χ_H(l). Give the tuple coefficient (s_R+J)^(−J) times the product of its w_i. For a fixed parent pattern A before the top insertion, write s=Σ_(l|A)χ_H(l). Its restored sum over all ordered distinct tuples is at most one: s_R+J≥s, and the unrestricted product sum is s^J. If s≥2J, the sum is at least 3^(−J), since the distinct ordered product sum is at least ∏_(i=0)^(J−1)(s−i)≥(s/2)^J, and s_R+J≤s+J≤3s/2. The coefficient depends only on the residual R once the selected tuple weights are moved to their own factor measures.

This uses all counts above the threshold, including unbounded numbers of possible selections. It permits smooth lower-prime weights without treating endpoint dyads as an error of order 1/log H.

### Smoothed tuple comparison with a designated largest variable

Partition the selected lower primes and the designated top p with smooth majorants on multiplicative intervals of ratio 1.01 and uniformly bounded overlap. Each bump equals at least one on its mesh cell and is supported within one adjacent cell on either side. Work first with a fixed tuple of lower mesh scales Q_i and top scale P. Write Q=min Q_i. Retain only tuples with all Q_i≤1.02P, necessary for an original ordered configuration, and residual P⁺(R)≤1.02P. These are restrictions on the mesh and residual, not on the comparison variables. Widening endpoints by two or three mesh cells costs at most a fixed multiplicity at restoration. The final true window is majorized by a smooth bump supported in 1/3<H(R_m−x)<3/2 and at least 1 on [1/2,1]. For its mass near the centre one may use additive log coordinates as in the earlier proof.

Normalize each mesh odds measure by the continuous mass of its *base* bump, comparable to 1/log H. The amplitudes χ_H on lower factors are uniformly smooth in rescaled coordinates; their masses themselves need not be bounded below. In the variables Q log(l/(l−1)), the discrete and continuous designated-top convolutions against that same window differ by O_N((Q/H)(log H)^(−N)) per tuple, for every fixed N. This applies to the independent product variables after dropping all ordering and distinctness restrictions. Here is why coincident dyad supports cause no change to that comparison.

* Low-pass at Q^(1/4). A smallest genuine *lower* dyad is left unchanged on both sides. Its smoothed prime-jump density is uniformly within O_N((log H)^(−N)) of its smooth continuous density; that density has bounded first derivative. This is the minimum-variable estimate proved in negative-power-successor-shells.md using the quantitative short-interval prime number theorem on intervals Q^(3/4+o(1)). Replacing the separately designated top dyad by its continuous counterpart against this common density costs the same order by dyadic quantitative PNT and partial summation. Its scaled jump derivatives are bounded because Q/P≪1. The designated top and minimum indices are distinct even when their supports overlap.
* Above Q^(1/4) and up to H^M for a sufficiently large fixed M, every free lower dyad gives a power saving by prime-reciprocal-exponential-sum.md. The lowest oscillation scale is at least H^(5a/4−b+o(1)). Choose J so that even J−2 free lower dyads suffice for the requisite product saving. Above H^M the smooth terminal test has rapid decay at scale Q/H. This proves the quoted comparison, including O(Q/H) as an upper bound on the window for both types of independent product tuples. Smooth exponent amplitudes and the narrow fixed multiplicative bumps are allowed by the same partial summation bounds. The frequency cutoff and J are independent of the degree k. The logarithmic accuracy N in the low-frequency comparison may be arbitrarily large at this fixed J.

The window factor has bounded size; the factor Q/H is its mass in the rescaled coordinate. No assertion of smoothness of an unlabelled cutoff at the largest prime is made. It was intentionally relaxed to a residual condition and a tuple condition, and the comparison model is allowed to be unordered.

### Weights, errors, and restoration into the exact full model

In the odds representation use 1/φ(R) and 1/(l_i−1) for real prime marks, and 1/(p−1) for the designated prime. Its replacement is dt/[(t−1)log t]. On a true or continuous enlarged terminal shell, conversion to V_k uses R_m T_m/log²T_m times r_m^k. Up to fixed two-sided constants independent of k (once H is large enough for that fixed k), this is

    [H/(log H)²] · [(log R + Σ log Q_i + log P)/log H]^k.

Indeed the mesh error in the numerator logs is O_J(1), the numerator is ≫_a,J log H, and the denominator log T_m is log H+O(1). The factor involving x and the positive shell endpoints stays bounded above and below. Thus the polynomial weight is frozen exactly at the residual and mesh scales for comparing the genuine and continuous densities. No factor raised to the power k survives in the leading constant.

Only residual R with |R_R−x|≪_J,x1/Q contribute, where R_R=φ(R)/R. At cutoff 1.02P their ordinary prefix probability is O(1/Q), by suppressing through H² with positive fixed probability then bounding the independent tail. The unrestricted prefix has E exp(log R/log H)=O(1). Splitting at log R/log H=10 log H gives a conditional kth-moment upper bound O_k((log H)^k/Q) for the product of that moment with the coarse-window indicator. Converting probability to 1/φ(R) adds O(log H), uniformly in the tuple. Hence the integrated absolute tuple comparison error, after summing all mesh tuples including their ordinary dyad mass products, is O_k((log H)^(k−1−N)) on one H. The sum of the mesh mass products is bounded because each factor is on a fixed positive exponent range in H; in an occupied top mesh one also has P≫H^a. Choosing N>k+2 makes the error summable over H=2^j.

On the genuine side one may drop true label distinctness and residual absence when obtaining a positive upper bound. After comparison remove from the continuous product any tuple with a repeated lower prime or a lower prime dividing R. These errors can be charged to the additive summable remainder, as follows. A repeated lower prime gives an extra odds O(H^(−a)) after merging it; one may instead fix that prime before using the remaining J−2 free lower variables. A lower prime dividing R costs O((1+ω(R))H^(−a)) with its position fixed. Here ω(R)≤log R/log 2 adds only fixed log powers in the preceding residual bound. Normalizing or dropping the finitely many corresponding dyad masses adds at most fixed log powers. If the smallest free scale Q' changes after fixing the collision, its window upper bound is O(Q'/H) and Q'/Q≤H^(b−a+o(1)). The power saving H^(b−2a+o(1)) absorbs all fixed log powers. The continuous top coincides with a true prime on a null set. Thus the squarefree parent R∏l_i is valid in the restored continuous sum.

For each such term write A=R∏l_i. On the enlarged positive terminal window Q_A/t→1 and T_A/t→1/x since t≪H^c=o(H). Its parent P⁺(A) is at most 1.2t by the small mesh enlargements and the residual cap, hence ≤Q_A+T_A. Its T_A≤X for large H≤X. The continuous offset is positive, ≤T_A, and above η_A because e_A(t−Q_A)=At/T_child ≫ H^(Ja−1+o(1)); choose Ja>2. These are actual terms of the full enlarged continuous model. Summing the smooth tuples for a fixed (A,t,H) costs at most a fixed overlap factor times the restored coefficient, at most one before this factor. There are only O(1) terminal H for each (A,t) in the enlarged shell. These statements and the 3^J discrete comparison factor prove (3).

## Consequence for high terminal tails

Fix α>0. For a fixed small final exponent a₀ (for instance a₀<1/3), an ordered edge with 0<v<T_A^a₀ has largest p≤T_m^(1/(2−a₀)+o(1)). Thus every sufficiently large terminal has p≤H^(2/3). Cover [α,2/3] by finitely many closed intervals on each of which one chart χ equals 1; each chart has smooth compact support strictly inside some (a,b) with b/a<1.05 and b<3/4. Apply (3) to each with c=3/4. By the pigeonhole principle, for some N_α, all terminals with more than N_α factors above T_m^α have 2J eligible non-top factors in one chart. Hence their total V_k mass on these incoming edges is at most C_α J_full,k+O_(k,α)(1), C_α independent of k. The trivial case α>2/3 has no such factors.

In the proof of the second-moment dichotomy, give the continuous model multiplier L+C_α before choosing k. Inequality (3) allows removal of this entire high-count region from the discrete side before the layer-cake return to U. It is allowable to do this together with the earlier two-prime removals. In the diagonal choices include successively more of the finite α=1/n restrictions, with the sum of their constants fixed before each moment degree is chosen. Increase horizons so h_X≫n N_(1/n); the resulting α_X=1/n gives (1) since each root-eligible p≤T_m and r_m≥h_X. The rare-parent corollary still applies to the further restricted true discrete family.

This conclusion concentrates the origin of high denominator height in the low-exponent prime factors. Large numbers of individually subpower factors, exceptional reciprocal offsets, and the independently bounded-height branch remain open.
