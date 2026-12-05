# Independent review of the regular-factor reduction

**Disposition.** The large-order claim in REGULAR_FACTOR.md follows from the stated hypotheses. The neighborhood estimate, component bound, irregular mixing estimate, Tutte parity condition and both sides of the factor inequality were checked on paper. Two refinements yield a factor of even degree at least d−2, using only the two-path count and Tutte's criterion.

The ordinary graph is simple and has finite order N. The proof uses d as its minimum degree and N≤(d+C)². Fix B bounding Δ−k, where k is the largest even integer at most d−1. Such a B exists uniformly since Δ(d−1)≤N−1 and d−k≤2. Put f(v)=deg(v)−k, so 1≤f≤B. Its total is even by the handshake identity and the parity of k.

## Cut check

For a set of x vertices the neighborhood bound d²x/(d+x−1) follows from the absence of repeated two-path endpoints. Its ratio to N tends uniformly to one when x≥εN for fixed ε>0. In particular every independent set has size less than N/16 once N is sufficiently large. For h≥N/8 vertices deleted, component representatives form an independent set, so the component count is at most h/2.

For h<N/8, a union of components with N/4≤x≤N/2 has neighborhood of size at most x+h≤5N/8, contradicting the bound above. More than 7N/8 vertices survive. If all components had size at most N/2, one would lie in the forbidden interval, or components of size below N/4 could be accumulated to reach it. Therefore one exceeds N/2. The union of the others has x<N/4. At such x>0 its neighborhood contains at least 3x vertices because d²/(d+N/4) tends to 4. Hence x≤h/2. This proves connectivity when h=0. For every h≥1, the component count is at most both h and 1+h/2.

## Elementary replacement for spectral mixing

For disjoint S,T let s=|S|, t=|T| and e=e(S,T). Count neighbors aᵥ in T at each vertex v∈S. The sum of aᵥ(aᵥ−1) is at most t(t−1). Cauchy gives e²≤s(e+t(t−1)), hence e≤s+t√s. For s<At with A fixed, set ρ=√(A/(A+1))<1. The inequality s+t≤N gives √s≤ρ√N≤ρ(d+C), so

    Σ_{v∈T} deg_{G−S}(v) ≥ dt−e ≥ ((1−ρ)d−ρC−A)t.

The coefficient tends to infinity with d. The mixing estimate in the original proof also checks directly: the two degree-vector cross terms contribute at most Dst/N each, and for centered indicators u,v symmetry and Cauchy give |uᵀAv|≤‖u‖‖Av‖≤M√(st). The elementary replacement removes its spectral prerequisites.

## Tutte check with minimum prescribed deletion degree one

In Theorem C of Tutte's *A Short Proof of the Factor Theorem for Finite Graphs*, the exceptional components are precisely those for which f(U)+e(U,T) is odd. Denote their count by Q. The required inequality is f(S)+Σ_{v∈T}deg_{G−S}(v)−f(T)≥Q.

- If s=t=0, connectivity and the even total give Q=0.
- If t=0 and s>0, f(S)≥s≥Q.
- If t>0 and s≥(2B+3)t, use Q≤1+(s+t)/2. The left side minus Q is at least s/2−(B+1/2)t−1≥t−1≥0.
- If t>0 and s<(2B+3)t, apply the elementary bound with A=2B+3. Its coefficient eventually exceeds 3B+4, which absorbs f(T)≤Bt and Q≤s+t≤(2B+4)t.

Deleting the f-factor gives the required spanning k-regular subgraph. In this argument k can be any prescribed integer with kN even, δ−k≥1 and Δ−k bounded by a fixed B. In the all-orders implication a single degree schedule is available: choose k(N) to be the largest even integer ≤floor(√N)−c−1, with c an integer bound on the original square-root loss. Applying the square-root assumption to a floor bound only changes the auxiliary constant C, since floor(√N)≥√N−1. The resulting regular degree still satisfies k(N)≥floor(√N)−c−2.

This is an independent paper review. It establishes a reduction and makes no claim that such regular graphs exist at every order. The factor theorem itself and this application have not been translated to Lean.

[W. T. Tutte, Theorem C, equation (6), with odd components defined in equation (3)](https://ftp.eecs.umich.edu/~pettie/matching/Tutte-short-proof-of-factor-theorem.pdf)
