# Gcd-weighted logarithmic deviations of the uncancelled Euler factor

Use the notation of uncancelled-factor-large-deviations.md (e0e6f873a64b923f81307b68cbeefd7d2274797c) and cancelled-prime-forest-moments.md (8037e7231552192f9e0f55b598b9259f2fca8fc4). For fixed 0<u<v<1 and 0<α<1,

    lim log E[G^α 1_{R_d∈[u,v]}]/log log H
      = lim log E[G^α 1_{R_d≤v}]/log log H = v−1.

The lower bound follows from the previously proved matching event with G=1. In particular dividing the weighted measure by its total E G^α=(log H)^o(1) does not change either exponent. The logarithmic limits concern fixed intervals.

For the upper bound choose β∈(α,1), 1<K<β/α, L=log log H, Y=L^K, and τ=1−α/β. Hölder and the β-moment give E[G^α 1_A]≤exp(o(L)) P(A)^τ for every event A. In particular the event that the log ratio loss after Y exceeds a fixed ε has weighted mass at most exp(o(L)−τεY), negligible. The case 2|d permits only m=2 (or no other selected primes with 2 present), so G=1 there and the weight is O(1/log H).

Otherwise the event in question has an early odd root subset S⊂[3,Y] as in the unweighted proof, with uniformly bounded sum of 1/(s−1) and δ(S)≤v exp(ε). For each candidate S its late exclusion event A_S involves only primes beyond Z=exp((log H)^η) for fixed η∈(0,1), so P(A_S)≤exp{−(1−η)(1−v exp(ε)−ε)L+o(L)} by the same uniform sieve. Conditional on A_S, the forbidden later bits are zero, all other bits retain their ordinary independent law, and every s∈S is still selected with probability 1/s. G=gcd(m,φ(m)) is increasing under insertion of selected primes, as is immediate from its cancelled-prime graph. Therefore E[G^β|A_S]≤E G^β=exp(o(L)), uniformly. Conditional Hölder shows that the cost of also marking every s∈S, with weight G^α, is at most

    P(A_S) exp(o(L)) ∏_{s∈S}s^(−τ).

The sum of these products over all subsets of primes up to Y is at most exp(Σ_{n≤Y} n^(−τ))=exp(O(Y^(α/β)))=exp(o(L)). This controls selection of the potentially future-dependent root subset while retaining the exclusion exponent from the late primes. Let H→∞ and then η,ε↓0.