# Long moving blocks at every subcritical cubic coefficient

Write C=(4/3)(∫₀¹(1−x²+x⁴)^(−1/2) dx)². For each real c<C, there are positive integers L=L(c) and n₀=n₀(c) such that for *every* strictly increasing integer B₃ row indexed by the positive integers and every n≥n₀, the rank interval (n,Ln] contains **n+1 consecutive** indices j with a(j)>c j³. The constants are independent of the individual row. One can replace n+1 by rn+1 for any fixed integer r by increasing L and n₀.

Choose c' strictly between max(c,1) and C. The uniform single-rank shell theorem in `PairWeightedCubicHorizon.md` supplies an integer B>1 so that every [M,BM] with M≥512B contains an i with a(i)>c'i³. Fix an integer k≥2 so large that c(1+1/k)³≤c'. For M=kn and n≥512B, take that i. If i≤j≤i+n, then kj≤(k+1)i and hence a(j)≥a(i)>c'i³≥cj³ for c≥0. These consecutive ranks lie in (n,(Bk+1)n]. When c<0, the claim holds directly because all row values are nonnegative. For a run of rn+1, apply the first conclusion at the larger base rn, giving L'=rL. At c=0 all positive entries except possibly the initial one already satisfy the inequality.

This conclusion uses the weighted one-rank theorem and the monotonicity of the enumeration. It does not require a global upper cubic deadline.

## Explicit coefficient 3/2

The same argument gives L=91·2^100000+1 and n₀=512·2^100000 for the threshold 3/2. Use c'=31/20, k=91, and B=2^100000. We have 30·92³≤31·91³. Set U=log B; since log 2>56/81, U>69000. For J from the cited weighted theorem, J²/6=C>1.55018 and J<10/3. Thus J²−6c'>0.00108 and 18J+5c'<68. The inequality

(JU−9)²−c'(2U+1)(3U+1)=(J²−6c')U²−(18J+5c')U+81−c'>0

follows from 0.00108·69000>68. The upper energy and lower test estimates in that theorem contradict each other at every M≥512B. The bound C>1.55018 uses the positive series in `finite-packing/PairKernelSeries.lean`, whose 40th partial sum has been checked with the pinned kernel.

The rational transfer is encoded in `finite-packing/RelativePriceBlocks.lean`. The analytic RMS shell implication comes from the cited manuscript. No claim of kernel verification of the real integral or the general upstream statement is made here.
