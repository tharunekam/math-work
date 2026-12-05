# How often can a B₃ enumeration follow a cubic on a dyadic window?

For a strictly increasing integer B₃ enumeration f(1),f(2),..., write

    E(N) = max_{N/2≤n≤N} |f(n)−αn³|,

where α>0 is fixed and N runs over powers of two. The proof is finite, so it also applies to finite initial segments up to their last available rank.

- For each fixed ε>0 and C≥0, the number of dyadic N≤X with E(N)≤C N^(3−ε) is O_(α,C,ε)(1+log log(X+3)).
- Along any set of dyadic ranks with E(N)=o(N³), the proportion of good ranks among 1,2,4,...,2^j tends to zero as j→∞.
- The first upper bound has the correct order when 0<ε≤1: there exist fixed α,C and one infinite B₃ enumeration for which at least (log log X)/(log 3)−O(1) dyadic N≤X satisfy E(N)≤C N².

There is no global cubic growth or density assumption on f. Existing signed-packing arguments already exclude globally regular B₃ sequences and force oscillation on windows of a fixed sufficiently large multiplicative width. Here the dyadic windows themselves need not be adjacent, and a matching construction shows the order of possible recurrence at quadratic error.

## One window occupies many signed integer values at every intermediate scale

Take a dyadic N≥16, and let H≥1 be real with

    max(24αN²,4E(N),1) ≤ H ≤ αN³/4.                        (1)

Use the integer ranks N/2≤i≤9N/16, 5N/8≤j≤11N/16. Their ranges are disjoint and have at least N/16 choices each. Set z₀=(i³+j³)^(1/3) and h=H/(12αN²). Every integer k in [z₀,z₀+h] satisfies j<k<N: the minimum z₀/N exceeds 11/16, the maximum is less than 0.81, and h≤N/48. The interval has at least h/2 choices since h≥2. The identity for the difference of two cubes gives 0≤α(k³−i³−j³)≤3αN² h≤H/4. The three approximation errors then give

    |f(i)+f(j)−f(k)| ≤ H/4+3E(N) ≤ H.

There are at least H/(6144α) ordered triples from this window. For distinct ranks i<j<k, the signed value f(i)+f(j)−f(k) identifies all three ranks: equality with another such expression gives equality of positive three-term multisets after adding both negative entries to the opposite sides. Since f(k) differs from f(i),f(j), it must equal the other negative entry. The positive pair then agrees in increasing order. Across different dyadic N the i-ranges are disjoint. Hence the *same* integer budget [−H,H] bounds the combined triples from all windows for which (1) holds. As that interval contains at most 3H integers, at most 18432α of these windows can cover any fixed H.

## Integrating the bounded overlap

For E(N)≤C N^(3−ε) let σ=max(2,3−ε)<3 and B=max(24α,4C,1). The intervals [B N^σ,αN³/4] are contained in (1) for large N and have uniformly bounded overlap. In coordinates u=log H each interval has integral

    integral du/u = log[log(αN³/4) / log(BN^σ)] → log(3/σ)>0.

All windows N≤X are contained below u=3 log X+O_α(1); discard a fixed finite number so that their lower endpoints in u exceed 1. Integrating the overlap bound with weight du/u proves the asserted O(log log X) estimate. If instead E(N)=o(N³) along a selected family, use the full interval in (1). Its ordinary length in coordinates u=log H tends to infinity along that family. The bounded overlap gives total length O_α(log X). Taking an arbitrarily large lower bound on the individual lengths beyond a fixed cutoff proves that the selected family has o(log X) members up to X.

## Quadratic-error construction giving the matching order

Use the folded construction in [NearCubicSubsequenceWindows.md](NearCubicSubsequenceWindows.md), with θ=1/2 and α=2²⁴. One may prescribe the dyadic rank N first and choose a prime p∈[16N,32N] by Bertrand's postulate. The smallest slope in the proof is now at least αθ²/(144·32²)>8, while N/p≤1/16 and y(N)/p≤α/(144·16³). Thus the same fixed integer bin width and the same matching proof give E(N)≤C N² for an absolute C, as long as p>2M for the largest old value M and N/2 exceeds the number of old ranks.

Starting from any sufficiently large first such window, take the next N to be the smallest power of two at least M+1, where M=f(N_old). By the previous quadratic approximation M=α N_old³+O(N_old²), so N/2 exceeds the previous length. The prime p≥16N now meets the prefix constraint. Inductively the successive accepted dyadic ranks satisfy

    log N_(j+1) = 3 log N_j + O(1),
    log log N_j = j log 3 + O(1).

The second assertion follows since the first term is sufficiently large and M is bounded above and below by positive constants times N_old³. Every sufficiently large X lies between consecutive such ranks. This proves the displayed lower count. This sequence has unbounded normalized values between its designated windows and does not have positive lower cubic density.

The signed-triple injection is [SignedPacking.lean](SignedPacking.lean). For the prior regular-case theorem and its sources see [upstream pull request 20770](https://github.com/lefttosolve2/open-math-agents/pull/20770).
