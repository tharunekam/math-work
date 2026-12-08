# Original sampling proves the exact rounding interface in the independent R1 reduction

Upstream PR 147329 at 3ffb49ba482bfeeb1343959cad2048aa906a72ac proposes a separate R1 reduction of Erdős 138. This note proves its printed H2 on paper; H1 is the published discrepancy theorem. The R1 contribution is owned by its original author. No new competing lease or filing is made. This derivation also supplies the exact original constants for the W9061593 R2 sampling method. External registered source: https://github.com/lefttosolve2/open-math-agents/pull/147329.

Use exactly the statement's notation. Let s=k−1, m=2^s, p=P, I={1,…,N}, δ=|A|/N and F=1_A−δ1_I on {0,…,p−1}. In particular ∑F=0. Set τ=(256 k² 2^k)^(−m), c=(τ/2)^3, α=(τ/4)^3. Preserve all colors on I. Independently include each outside point in B with probability δ. Put g=1_B−δ and X=g−F, so the exterior X are centered independent variables with ranges of length one; X vanishes on I.

For any nonempty ordinary AP Q contained in range p, Hoeffding gives
```
Pr{|∑_Q X|>sqrt(3 |Q| log p)} ≤ 2p^(−6).
```
Using |Q| rather than its smaller number of exterior sites is safe; if no exterior site appears, the event is empty. For |Q|≥2 the triple (a,d,L) can be chosen with 0≤a<p, 1≤d<p and 1≤L≤p; all singletons can be represented with d=1 and empty Q contributes no event. There are at most p³ relevant triples, also including Q=range p (a=0,d=1,L=p). Thus simultaneous failure has probability ≤2p^(−3). On a good outcome |mean X|≤sqrt(3 log p/p). Since f_B=1_B−|B|/p=g−mean X, for every Q on the SAME outcome,
```
|∑_Q(f_B−F)| ≤ sqrt(3 |Q| log p) + |Q|/p * sqrt(3 p log p).
```
This gives exactly H2's progression inequality and includes the shift of the global empirical mean.

In a true s-cube, if all its m physical vertices are distinct the expected product of g equals the product of F, also when several vertices are outside I. If there are repeated physical vertices, a difference of products is zero when all vertices are in I, and has expected absolute value ≤1 whenever there is an exterior vertex (the F product then vanishes, and |g|≤1). Any two distinct Boolean corners collide with probability exactly 1/p over the directions: their nonzero signed difference is a surjective linear form. Hence E C_s(g) ≥ C_s(F)−m²/(2p) ≥ c−m²/(2p). Pointwise C_s(g)≤1. Good outcomes therefore include one with C_s(g)>α+m sqrt(3 log p/p) as soon as
```
m²/(2p) + 2p^(−3) + m sqrt(3 log p/p) < c−α .
```
Indeed an opposite bound on every good outcome plus its complement's probability would contradict the expectation. On this good outcome, telescoping all m bounded true factors gives C_s(f_B)>α. The natural representative B⊆range p meets every other requirement.

## Literal tower constants

Let b=2^(k+7), t=8+k+2log₂ k≤8+3k. Then log₂(1/τ)=m t. For k≥4,
```
6+2log₂m+3mt ≤ 2^(b−1).
```
For example 8+3k≤2^(k+1) for k≥4 (check 4, then double), and hence 3mt≤3·2^(2k). Also 6+2(k−1)≤2^(2k); their sum is ≤2^(2k+2) with 2k+2≤b−1. All constants apply already at k=4. This gives α∈(0,1/2] and log₂(1/α)≤2^(b−1). The registered β=α^(2^(2^(s+9))) has log₂(1/β)=2^(2b)log₂(1/α)≤2^(3b−1), so β≥√η where η=2^(−2^(3b)); also β≤2^(−20). The latter follows from α≤1/64 and 2^(2b)≥4.

By the literal four-level lower bound on N, log₂ p≥2^(2^(2b)); in particular log₂(p)/4≥2^(b−1). Thus p^(1/4)≥64 m²/τ³. Since log p≤√p (the maximum of log x/√x on x≥1 is 2/e), the above error sum is at most (m²/2+2+2m)p^(−1/4)≤4m²p^(−1/4)≤τ³/16 < c−α=7τ³/64. This argument even leaves unused the additional separate hypothesis 2<N^η. Every probabilistic and analytic term above is for the original finite prime group and original physical ordinary progressions, with the same B in the cube and in every progressions test.
