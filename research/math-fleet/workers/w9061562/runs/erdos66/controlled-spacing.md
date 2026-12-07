# Consecutive integer windows with controlled spacing

Write r_A(n) for the number of ordered pairs in A² summing to n, and log for the natural logarithm.

**Theorem.** Fix c>0 and any function h:[2,∞)→[1,∞) with h(x)=o(log x). There exist a single A⊂N₀ and an increasing sequence of integers X_j→∞ such that

    sup_{X_j ≤ n ≤ X_j exp(h(X_j))} |r_A(n)/log n − c| → 0,
    log(X_{j+1}) / log(X_j) → 2.

Every integer in each displayed window is covered, including both integer endpoints. The uncovered gaps still prevent a conclusion about the full Erdős problem. Deleting 0 gives the positive-integer convention and changes a count by at most two. No priority claim is made.

## Choosing the finite stage

Suppose the prefix through the integer Y has already been fixed. Start with Y large and choose a prime Y<p<2Y, by Bertrand's postulate. Set

    J = max(log log p, sup_{p² ≤ x ≤ p⁵} h(x)),
    ν = sqrt(log p / J),       K=L=floor(ν^(1/3)),       M=K p²,
    μ=K L²,                   λ=(c/π)log(M)/μ.

The little-o assumption implies J=o(log p), including for nonmonotone h. Thus K,L→∞, μ∼ν, J=o(λ), and K=o(log p). In particular the sign-pattern hypothesis in tagged-parabolas.md holds for all sufficiently large p.

Take the cyclic set D=D_L in Z/M from cyclic-and-integer-windows.md. It has r_D(r)=μ(1+o(1)) uniformly over cyclic residues. Use its least representatives between 0 and M−1. Write Q=ceil(λ²)+2, X=MQ and R=ceil(Q exp(J))+2. Then p²≤X≤p⁵ eventually, h(X)≤J, log R=o(λ), and log X∼2 log p.

The finite independent rounding argument in subpower-integer-windows.md provides a set B⊂[0,R] with r_B(q)=(π+o(1))λ at every integer Q−1≤q≤R. It chooses i with probability min(1,sqrt(λ/i)), with 0 included. At any fixed q the distinct unordered off-diagonal representation events are independent. The clipped arcsine sum gives mean (π+o(1))λ uniformly for q≥λ², and the Chernoff bound and log R=o(λ) give simultaneous concentration. Form the ordinary set S=D+M B. For n=qM+r, if U and V count pairs of representatives in D with sum r and r+M, respectively, then r_S(n)=U r_B(q)+V r_B(q−1) and U+V=r_D(r). Hence r_S(n)=(c+o(1))log n for every integer X≤n≤X exp(h(X)).

## Preserving an arbitrary earlier prefix

The finite set S lies inside the full periodic lift of D. In an aligned interval [mp,(m+1)p), the low field digit x runs once through F_p and the high field digit v=m mod p is fixed. An element of the lift must satisfy

    x² = (H+j)(v−d) in F_p

for one of the K tags j and one of the L vertical offsets d. Here H is the admissible field parameter of the parabola construction. Each equation has at most two roots. Thus every such aligned interval contains at most 2KL elements of S, independently of which quotient blocks B retained.

Copy S above Y through the end of its new window while leaving [0,Y] exactly as previously specified. For n in that window, n>2Y; an affected representation therefore has exactly one entry at most Y. Its other entry is unchanged and belongs to S∩[n−Y,n]. This interval meets at most two aligned intervals of length p because Y<p. There are at most 4KL possible other entries, each contributing at most two ordered pairs. Consequently the change to r_S(n) is at most 8KL. This is o(log p) since K=L=floor(ν^(1/3)). The bound holds for every previous prefix, irrespective of its size or self-counts.

Freeze up to Y_new=floor(X exp(h(X))) and repeat. The resulting prefixes are nested and subsequent stages cannot affect any earlier target. The error estimates tend to zero along the resulting primes. Finally, the prime after a given window satisfies log p_next=log Y_new+O(1)=(1+o(1))log X. Since log X_next∼2 log p_next, the asserted spacing follows.

## Scope and dependencies

This is an ordinary mathematical proof. The finite-field method adapts Cilleruelo, Ruzsa and Vinuesa, *Generalized Sidon sets*, especially Lemma 3.2 and Theorems 3.1 and 4.1; see finite-construction-precedents.md. The subpower criterion uses the finite cyclic construction, both carry identities, and a finite random set on the quotient. It does not require uniform cyclic asymptotics for every modulus. The claim about all moduli is a separate result in all-cyclic-moduli.md. The formal/core directory records which algebraic and discrete counting components have been checked in Lean.

