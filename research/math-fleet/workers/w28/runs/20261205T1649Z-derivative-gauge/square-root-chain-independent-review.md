# Independent review of the contracting marked-prime rings

Fix an interior x in (0,1), H=1/h, and the ordinary independent prime marks with probabilities 1/p. Define U₀=H, Uₛ=c√Uₛ₋₁ and the disjoint rings [Uₛ,(1+ε)Uₛ]. For fixed c>1 let k be the last index with Uₖ≥L, where L is a sufficiently large constant compared to c². The event requires a hit in [x−h,x+h] and at least one selected prime in every one of the k rings.

Summing over one such selected prime per ring can overcount. For each fixed tuple its deletion replaces the selection probability by the odds ∏1/(p−1) times the law with the tuple absent. The latter absence indicators may be discarded for an upper bound, so one may count backwards at each fixed value Y of the undeleted full law. This argument applies directly to the infinite product using independence of finitely many coordinates and requires no truncation.

After removing the first j primes, the remaining value belongs to an interval whose logarithmic diameter is bounded by
$$
 \log \frac{x+h}{x-h}+
 \sum_{s\le j}\left[\log\left(1-\frac1{(1+\varepsilon)U_s}\right)
                       -\log\left(1-\frac1{U_s}\right)\right]
 \le C_x h + \frac{2\varepsilon}{U_j(1-c^2/L)}.
$$
Indeed the logarithmic ring oscillation is ≤2ε/Uₛ for Uₛ≥2 and Uₛ₋₁/Uₛ=Uₛ/c²≥L/c². At the next reverse choice the logs of Y(1−1/p) are spaced by at least ((1+ε)Uⱼ₊₁)^−2 even over all candidate integers p. For j≥1 this spacing exceeds the preceding diameter after choosing ε sufficiently small versus c^−2 and taking H large, since hU₁c²=o(1). For j=0 the original interval instead permits Oₓ(1+c²) choices. This is the only multiplicity factor. The accumulated odds are at most C∏Uₛ^−1 because Σ1/Uₛ is bounded. Telescoping the scale recursion gives ∏Uₛ=Hc^{2k}/Uₖ. The final scale lies below (L/c)² and the exact expression Uₛ=c²(H/c²)^(2^−s) implies k=log₂ log H+O_{c,L}(1). The claimed bound is therefore Oₓ,꜀,ᴸ(h/(log H)^{2log₂c}). It is uniform in large H at each fixed x, and uniform for x in a compact interior interval with its constant.

**A fixed-power version on five rings.** Take c=H^(1/100), k=5 and ε=H^(−1/50)/100. Then Uₛ=H^βₛ with βₛ=1/50+(49/50)2^−s. Consecutive scales are separated by powers of H. Uniformly in these five rings, the sum of reciprocal scales is at most 2/Uⱼ, and for j≥1 the previous diameter times ((1+ε)Uⱼ₊₁)² is <1 for large H: the width contribution is ≤4/100 up to a factor tending to 1, while hU₁ c²→0. The first reverse stage has Oₓ(H^{1/50}) choices. Here β₅=81/1600 and ∏Uₛ=H^{1+1/10−81/1600}. Thus the joint probability is
$$
 O_x\!\left(H^{1/50-1-1/10+81/1600}\right)
 =O_x(H^{-1-47/1600}).
$$
All five rings grow in absolute width. At the last, the width is U₅^{49/81}/100; the exponent of the width relative to Uₛ is at least 49/81 for all other rings as well. The prime short-interval theorem with exponent strictly greater than 17/30 thus guarantees asymptotically many primes in these intervals, although the bound itself only uses integer spacing. The variable-c result changes the event by shrinking the relative widths. These are joint-probability statements; they do not bound the unconditional probability of an h-window or decide the derivative-prize root.
