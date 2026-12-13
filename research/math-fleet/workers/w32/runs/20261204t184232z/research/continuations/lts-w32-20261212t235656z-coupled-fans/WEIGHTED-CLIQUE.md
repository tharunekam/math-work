# Weighted valuation-clique obstruction for noncanonical multiplier fans

Retain the actual masks A=QU, B=PV in COUPLED-FANS.md. P,Q are coprime positive odd integers. At a nonzero pin alpha in U write alpha=g alpha0 with g its positive coordinate content and alpha0 primitive. Put P0=P/gcd(P,g^2). Since P divides N(alpha), P0 divides N(alpha0).

For an actual equal-distance target pair beta,beta' put delta=beta-beta'. The radial identity P(t-t')=2g alpha0 dot delta implies P/gcd(P,g) divides alpha0 dot delta (P is odd), hence P0 divides this dot product. If P0>1, every prime dividing P0 is coprime to the first coordinate x of alpha0: otherwise N(alpha0)=0 mod p implies the second coordinate y also vanishes mod p, contradicting primitivity. The identity

    x^2 N(delta)=(x delta_x+y delta_y)(x delta_x-y delta_y)+N(alpha0) delta_y^2

then proves P0 divides N(delta) by cancellation of the invertible x^2. The P0=1 case is automatic. This precise elementary step is already kernel-verified as Fleet661RationalPinEnergy.isotropic_direction_norm in the 874-entry research receipt; the full clique theorem is not formalized.

For each beta choose ANY factor gamma of Gaussian norm Q dividing beta, represented by a word a=(a_j) with 0<=a_j<=k_j in the split-prime factors of Q=product q_j^k_j. This includes duplicate possible representations, central valuations, nonprimitive multipliers and arbitrary sparse selections. For beta,beta' with selected words a,b their difference has a common Gaussian divisor of norm Q/D, where

    D=product q_j^|a_j-b_j|.

This follows by taking the smaller exponent of each of the two conjugate prime factors. Because P0 is coprime to Q, the actual squared secant is divisible by P0 Q/D. It is positive and at most 4 Q r_B^2, so every genuine same-pin equal-label pair satisfies

    D >= P0/(4 r_B^2).

This bound also applies to equal word tags (D=1). For P0>4r_B^2 no actual fiber contains two targets from the same factor patch. It is not a claim that all eligible tags collide.

For any m distinct targets in one actual fiber, sum the absolute exponent differences over all unordered pairs. At each prime, each of k_j threshold cuts contributes c(m-c)<=floor(m^2/4). Hence the product of pairwise D's is at most Q^floor(m^2/4), regardless of repeated words. Multiplying the necessary lower bounds gives the weighted clique inequality

    (P0/(4 r_B^2))^(m(m-1)/2) <= Q^floor(m^2/4).

In particular P0>4 r_B^2 Q^(2/3) forbids any triple in a fiber, proving K>=n/2 if even one pin meets the strict inequality. More generally P0/(4 r_B^2)>Q^(1/2+eta), eta>0, Q>1, gives m-1<1/(2eta). In the comparable-modulus case P asymptotic to Q, a pin primitive at P (P0=P) requires r_B>=Q^(1/4-o(1))/2 up to comparable constants if its actual fiber sizes grow without bound. This obstruction is independent of the count of radial indices and holds even when the multiplier radius grows polynomially in the prime product. For root-scale K, every pin would have a fiber of size >=n/K, hence all pins must obey the appropriate content budget. It is necessary only; sufficiently central contents or large multipliers may evade it. No unrestricted root proof.

The extra arithmetic replay chooses canonical factor words by exact Gaussian division (not by a floating angle), then tests every actual colliding target pair and all actual triples and maximal fibers in the selected masks. It checks divisibility by P0 Q/D, the pair inequality, the triple upper envelope, and the full clique bound. For n=48, maximum fiber 4 but at a primitive pin only 2 in A and 1 in B. In the larger cases every P-primitive or Q-primitive pin is actually injective. All 301 strong-threshold pins have capacity <=2. Same-worker mathematical review and exact computation. No external review or independent replay of this extra factor-tag source. The proof uses positivity of nonzero secants, not possible residue counts; no claim of all candidate primes active for an infinite family. The earlier 874 receipt and the new 878 checker are research only.
