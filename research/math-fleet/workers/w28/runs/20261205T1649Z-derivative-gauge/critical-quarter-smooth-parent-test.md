# Quarter-power smooth parents account for every possible critical-prime component

Write H→∞, h=H^{-1}, R=∏_p(1−1/p)^{B_p}, and V(H)=∏_{p≤H}(1−1/p). Suppose the CDF of R has finite positive derivative d at x∈(0,1). Fix a bounded interval I with positive length, 0<a<b and the event A_H that some marked prime lies in [a√H,b√H]. Let E_I={R∈x+hI}. For 0<ε<1/16, define

    S_{H,ε}(I) =
      H V(H) Σ_{m squarefree, P⁺(m)≤H^{1/4+ε}} 1/φ(m)
        · Σ_{a√H≤p≤b√H prime: (φ(m)/m)(1−1/p) ∈ x+hI} 1/(p−1).     (1)

The term m=1 is allowed. The sum is finite. Then

    lim_{ε↓0} limsup_{H→∞} | H P(E_I∩A_H) − S_{H,ε}(I) | = 0.         (2)

In particular, there is a diagonal ε_H↓0 for which the difference tends to zero. The assertion does not require either sequence at a fixed ε to have a limit. It reduces any surviving critical-prime mass to a test of actual Euler ratios with all other prime factors at most H^{1/4+o(1)}. If x=3/4 and a term contributes, K=4φ(m)−3m>0 for large H, m≫√H, and the exact inner test is H(pK−4φ(m))/(4mp)∈I (with the same endpoint conventions).

**Erase unwanted marks.** Write B_{H,ε} for the event that exactly one prime of [a√H,b√H] is marked and every other prime up to H exceeding H^{1/4+ε} is unmarked. For large H the critical band lies above the cutoff. The fourth-root theorem 2b466059c094592de17a07edd8a7f5c3fe5e5dee gives O_ε(h/log H) for E_I with a critical mark and any distinct marked q in [H^{1/4+ε},H^{1−ε}]. The higher endpoint exponent band (1−ε,1] is inside (30/43,∞). The established conditional Poisson mark law (conditional-poisson-marks.md in the W28 derivative-gauge run) gives

    P(∃ marked H^{1−ε}<q≤H | E_I) → 1−exp(−∫_{1−ε}^1 du/u) = ε.

Rounding endpoints is immaterial by the same theorem, or use a slightly wider continuous exponent interval and let its endpoints decrease to the prescribed ones. Consequently the normalized mass lost on passing from E_I∩A_H to E_I∩B_{H,ε} has limsup at most ε d |I|. This uses the ordinary joint law, not an independence assertion concerning the rare critical prime.

**Removing the infinite tail uniformly in prefix events.** For any event B determined by the bits through H, replacing R by its prefix R_H inside E_I produces difference o(h) uniformly in B. Here are details. In log coordinates y=−log x let Z=HΣ_{p>H}B_p log(p/(p−1)). It is independent of Y_H=−log R_H, and EZ≪1/log H. Finite full upper density yields P(|H(Y_H−y)|≤u)≪(1+u)/H for u≥0 by also requiring Z≤1. Given Z>t>0, either a fixed bounded full log window or its prefix counterpart forces the prefix into |H(Y_H−y)|≤C+Z; the joint contribution is ≪ h E[(C+1+Z)1_{Z>t}]=o_t(h). When Z≤t, disagreement is possible only in fixed t/H collars of the endpoints measured in the full Y variable. The ordinary derivative of Y at y is xd, so their masses have limsup after division by h of O(t). The log image of the fixed ratio-coordinate window has endpoints y+O(h) with expansions to o(h); squeezing gives the same estimates. Let t↓0. This proves the uniform assertion.

On B_{H,ε} the exact finite prefix probability in x+hI is S_{H,ε}(I)/H, by its prime odds and the no-mark factor V(H). Together these estimates prove (2). At x=3/4 use (φ(m)/m)(1−1/p)−3/4=(pK−4φ(m))/(4mp). Also (φ(m)/m)−3/4=3/(4p)+O_I(H^{-1})>0 and is O(1/√H), so K≥1 entails m≫√H.

## A successive critical chain

For fixed j≥0 let Q_s=H^{1/2^{s+1}} for 0≤s≤j and fix multiplicative bands [a_s Q_s,b_s Q_s], all a_s>0. Under the weaker finite upper-density assumption, the joint fine-hit mass with a distinct marked prime in every specified band and an additional distinct mark q in any fixed compact exponent subinterval of (2^{−j−2},1) is O(h/log H).

Indeed at step s<j an incoming retained full-ratio window of width O(Q_s^{-2}) and a marked p≈Q_s allow only O(1) integer candidates p after deletion, by derivative r/p²≍Q_s^{-2}. The deletion costs O(1/Q_s) and the new residual lies in a fixed O(1/Q_s) interval about x. For an extra exponent in (2^{−s−2},2^{−s}), apply the fourth-root theorem at step s, requiring p_s and q and ignoring all later marks. Its probability after earlier deletions is O(Q_s^{-2}/log Q_s) times ∏_{i<s}O(Q_i^{-1}), equal to O(h/log H) at fixed depth. These open exponent intervals overlap, and their union through j is (2^{−j−2},1); cover the compact target by finitely many smaller closed pieces. Each q is distinct from the selected anchors. The requirement of an actual mark in each intermediate multiplicative band is essential to this proof.

## Many lower marks and the remaining arithmetic

For any fixed compact interval J⊂(0,1/4) there exists K_J<∞ such that E_I∩A_H and at least K_J marks with log p/log H∈J has mass O_J(h/log H), under finite upper density. To see this, first take J=[u,v], 0<u<v and v/u<1.1. Use the uniform normalized many-prime tuple kernel bound in high-factorial-all-cutoff-tangents.md in the W28 derivative-gauge run: for m≥m_0(u,v), each fixed choice of m dyads of sizes U_1,...,U_m in [H^u,H^v], U=min U_i, has, after independent prime-odds sampling and a fixed smooth majorant, conditional fine-window probability ≤C hU for any retained point, with support within C/U of y. This is its Fourier/short-interval estimate before invoking differentiability, with coefficients 1. Sharp dyads have smooth positive majorants of bounded relative odds; truncated dyads can be enlarged. Delete one critical p and m distinct low marks; drop their absence and distinctness constraints in the resulting nonnegative upper bound. The p-shift O(H^{-1/2}) is O(1/U). The retained full law assigns O(1/U) to the coarse support. The product of the low dyad odds, summed over their m indices, is O_J(1) by Mertens' theorem, while all possible critical p contribute O(1/log H). Thus the upper bound is O_J(h/log H). For wider J cover by finitely many narrow bands, and apply the pigeonhole principle with the sum of their thresholds. This establishes a bounded lower-band count on an order-one critical component; it does not give a zero count.

A single smaller mark separated from the preceding critical scale has no such high-tuple smoothing. More precisely, for a sequence of fixed dyadic mark ranges H^{β_i}, β_0=1>β_1≥...≥β_r>0, the crude spacing deletion bound, followed by the finite upper-density gate, has order

    H^{−β_r} ∏_{i=1}^r H^{−β_i} max(1,H^{2β_i−β_{i−1}})
       = h · H^{Σ_i (β_{i−1}−2β_i)_+}.

The displayed equality follows by telescoping. It illustrates the cost of a missing intermediate square-root-scale mark even when later deletions are plentiful. Whether the quarter-power smooth sums in (1) yield a nonzero critical component, and whether an ordinary finite positive derivative exists, remain undetermined.