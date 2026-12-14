# Valuation-spread circle product certificate (research only)

Exact root remains open. Continuation generation 178, operations claim ce1c7ab2eb04d07484a2edc1abb076b938a62ec6; source head 5c971bb196645ab8d20e3e360697556d4ea5a849. This strengthens generation 176's pinned-circle Vandermonde bound and does not assert historical priority.

Let O=Z[ω], N(x+yω)=x²−xy+y². Take an actual pin a and distinct opposite targets b_i with positive common norm L=N(b_i−a), i=1,…,k. Write z_i=b_i−a, V=∏_{i<j} N(z_i−z_j), C=binom(k,2). For a rational split prime p=π π̄ (up to units), let s=v_p(L), e_i=v_π(z_i), so v_π̄(z_i)=s−e_i. The identity

    N(z_i−z_j) z_i z_j = −L (z_i−z_j)^2

follows from conjugate(z)=L/z. Taking v_π gives exactly
    v_p(N(z_i−z_j)) = s−e_i−e_j+2v_π(z_i−z_j).
If e_i≠e_j the final valuation is min(e_i,e_j), hence the exponent equals s−|e_i−e_j|. If e_i=e_j=e, it equals s+2(v_π(z_i−z_j)−e), with nonnegative even excess. This covers s=0, not just selected primes. For each level t=1,…,s, let h_t=# {i:e_i≥t}. Then Σ_{i<j}|e_i−e_j|=Σ_t h_t(k−h_t) ≤ s floor(k²/4). Therefore v_p(V) ≥ s [C−floor(k²/4)]=s f(k,2), where f is the balanced-bucket pair count. At inert primes, the common rational norm exponent s is even, each z_i lies in p^(s/2)O, and every secant norm is divisible by p^s. At the ramified prime 3 each z_i is divisible by (1−ω)^s; again every secant norm is divisible by 3^s. Unique factorization follows from Euclidean norm (round coefficients in O).

Factor L=I B where I is the product of inert and ramified prime powers, B the product of split prime powers, with empty products 1. Then I^C B^f(k,2) divides V. At each selected prime p not dividing L, let r_p be the exact number of eligible local residues on the pinned hyperbola; r_p≤2q_p as in generation 176. At least f(k,r_p) pairs share both coordinates, giving p^(2 f(k,r_p)) dividing V. These primes are disjoint from B and I. Thus
    I^C B^f(k,2) ∏_{selected p∤L} p^(2 f(k,r_p)) | V.
By the complex Vandermonde/Hadamard estimate V≤k^k L^C. Cancelling positive factors yields the integer certificate
    ∏_{selected p∤L} p^(2 f(k,r_p)) ≤ k^k B^floor(k²/4).
Only the split part B appears on the right. In particular no inert or ramified label mass pays the selected-prime collision budget. All split prime powers of L (including unselected primes) are charged; this avoids counting only selected primes dividing L. This is a necessary cap on actual fiber cardinality, not an upper envelope for the complete palette.

Quantitative consequence: suppose q_p≤q0 for all selected p∤L and S=Σ_{selected p∤L} log p>0. Using 2 f(k,r_p)≥k²/(2q0)−k and floor(k²/4)≤k²/4 gives
    k(S/(2q0)−log B/4)≤S+log k.
For S≥q0 log B and S≥log n, any such fiber of size k≤n satisfies k≤8q0. If these hypotheses hold for all actual labels at a pin with n opposite targets, K≥n/(8q0). This is uniform in imbalance and needs q0=O(sqrt(log n)) to exclude epsilon/H. No assertion that the hypotheses hold for every wide-strip label. The cancellation also works with the exact r_p and exact f rather than the asymptotic simplification.

A stronger data-dependent identity includes the exact cut counts h_t and the excess terms at equal valuations. These are computable only after specifying actual targets; using them as a predicted palette bound without knowing those targets would be circular. The universal certificate above uses only the actual pin and label, local sets and known factorization. No independence of residue coordinates is assumed. No external reviewer or official root checker; an exact computational audit follows.
