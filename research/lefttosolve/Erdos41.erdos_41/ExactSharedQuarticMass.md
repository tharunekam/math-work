# Exact mass of shared-coordinate quadruples

Let a finite set of N distinct site labels carry numbers uₐ. Give the ordered pair (a,b) weight Wₐᵦ=uₐ+uᵦ, and write L=Σuₐ and Q=Σuₐ². Sum Wₐᵦ W𝚌𝚍 over all ordered pairs of ordered pairs that have at least one common label, each quadruple counted once. The result is

    4[(N²−3N+3)Q + 3(N−1)L²].

The identity allows repeated labels within either pair.

For a fixed label z, the total weight of ordered pairs containing z is 2Σₓ W𝓏ₓ−W𝓏𝓏=2((N−1)u𝓏+L). The sum of its square over z counts a quadruple once per distinct shared label. A quadruple counted twice has two distinct labels a,b on each side. For each unordered {a,b}, its four ordered versions have total 4(uₐ+uᵦ)². Thus the answer is Σ𝓏4((N−1)u𝓏+L)² minus 4Σₐ<ᵦ(uₐ+uᵦ)². The last sum before its factor four equals (N−2)Q+L², which gives the stated formula. For N=0, both sides vanish.

If the four choices a=c, a=d, b=c, b=d are counted separately, their combined mass is 4Σ𝓏 (Nu𝓏+L)²=4[N²Q+3NL²]. For uₐ=w(a)² the weights are nonnegative, and this gives the unconditional upper 16N²Q by L²≤NQ.

The finite smoothing theorem CubicPairWeightBound.energy already proves that the primitive contribution is at most 8H²Q. Each shared-coordinate quadruple contributes at most H times its weight. Consequently the full energy is bounded by

    8H²Q + 4H[(N²−3N+3)Q + 3(N−1)L²].

Here Q=Σw(a)⁴. This replaces the earlier shared term 16HN³ maxₐ w(a)⁴. The formula counts only shared-coordinate records, so it requires no restriction on the density of old differences in a finite H-window.

Run `node exact_shared_quartic_replay.mjs` for direct enumeration of 48 input vectors, including repeated pair entries and empty supports. SharedQuarticTotal.lean is a separate kernel development for the unconditional 16N²Q bound.
