# Progressions that force both Fibonacci indices above 3

There is an explicit progression of even inputs and an explicit progression of odd inputs on which **every** original representation has s≥4 and t≥4. Each progression is locally supported by a stated pair of indices. In particular, each contains infinitely many represented inputs by Dirichlet, and even arbitrarily large clusters of distinct prime residuals with one squared index fixed, by the argument in [FIXED-SQUARE-CLUSTERS.md](../compact-cover/FIXED-SQUARE-CLUSTERS.md). The even example uses index period 1440 and supported pair (1440,7); the odd example uses index period 720 and supported pair (4,4).

There are also explicit supported progressions on which every linear index satisfies s≥9 (even inputs) or s≥10 (odd inputs), regardless of how the squared index varies. A separate even progression has t≥4 regardless of the linear index. Every certificate records *all* excluded periodic classes in each coordinate, not just its first uninterrupted run of exclusions. These are lower bounds on the indices of witnesses for specific progressions.

## Proof for each certificate

The integers n ≡ b mod D satisfy first n ≡ r mod M, where M is twice the product of distinct listed odd primes. The certificate lists one residue r mod p for every such prime and a common Fibonacci period T. For each pair of indices modulo T, check the exact oddness restrictions and gcd(r−F_s−F_t²,M). If an entire row or column has no eligible coprime pair, a representation using that index would have residual prime dividing M. An odd residual then belongs to the listed primes P.

To eliminate equality with these exceptional prime divisors, impose a further residue modulo q=433494437 = F_43, which has Fibonacci state return by time 172. The verifier checks primality by trial division and the return by explicit recurrence. Compute the set of residues p+F_i+F_j² modulo q for p∈P and 0≤i,j<172. Pick h outside this set and different from the proposed supported shift modulo q. The displayed b and D satisfy both congruences by CRT, D=Mq. On this actual progression an original prime residual cannot equal any p∈P. Every deleted row and column is therefore excluded without exceptions, including at arbitrarily large indices.

The independent verifier generates the Fibonacci recurrence modulo the composite M and checks every single pair on the full square by an ordinary gcd. It verifies each prime with recursive Lucas certificates or trial division, all extra congruences and every supported seed. For the even joint example it computes 204132 locally surviving pairs on the 1440² square before excluding the auxiliary values. For the odd joint example it computes 50412 on the 720² square. All moduli, least nonnegative residues, allowed seeds and exact blocked residues are in certificates.json. Run from the research packet root:

    python3 index-obstructions/verify.py . index-obstructions/certificates.json

The search uses coordinate updates and weighted repair to find certificates; its choices do not enter the independent proof. The finite computations and the two consequences from Dirichlet and Maynard are research on the open parent.
