# The primitive (5,3,p) divisibility step

The registered parent is `reductions/BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R2.lean`. Its immutable blob is `ae7640dec35b85457d528fe98ed5ee82a4c8fff9`. The requested conclusion is that 6 divides the signed integer X. Establishing 2 ∣ X and 3 ∣ X suffices. The source credits @njridings.

## Why checking finitely many moduli cannot settle this step

For any fixed positive modulus M and any prime lower bound B, form the product D of all prime divisors of M greater than 3 (the empty product is 1). Set X=(2755D)², Y=16 and Z=X⁵+4096, with 2755=5·19·29. Then X is coprime to 6 and all three are nonzero and pairwise coprime. Indeed X is odd, and any common prime of X and Z divides 4096. Also Z is odd. Modulo 3, X≡1, Y≡1, and Z≡2. Modulo 5, Z≡1. All the divisibility disjunctions hold and 16⁴≡11 (mod 25).

Each prime q>3 dividing M divides D and X, so Z≡4096 (mod q), which is nonzero. The primes 2 and 3 have already been checked. Thus gcd(Z,M)=1. Pick a prime p>max(B,113) satisfying p≡1 (mod φ(M)), by the elementary theorem on primes in the progression 1 (mod k). Euler's theorem gives Zᵖ≡Z≡X⁵+Y³ (mod M). This proves that even an arbitrarily large finite combined congruence test admits a primitive tuple satisfying every side condition while failing both 2∣X and 3∣X. It leaves the global integer equation as the indispensable input.

## Global input

The relevant paper is Manvir Jaswal, *Real multiplication and the generalized Fermat equation x⁵+y³=zᵖ*, 2026, DOI 10.5281/zenodo.23149237. Its Theorem 6.15 treats 5∣X with Y in the residues ±6, ±8, ±9, ±12 modulo 25. The proof invokes a congruence with a Hilbert newform having complex multiplication. Proposition 6.6 then forces both 2∣X and 3∣X. The subsequent type comparison proves a stronger impossibility. The paper explicitly states the external modularity and level-lowering inputs for the full theorem. A reference alone supplies no Lean theorem.

The immediate formal tasks are the finite fourth-power residue classification, the modular obstruction above, and transport of an actual global theorem into the exact public hypothesis. These have separate proof obligations. No solution or checker receipt is claimed for the global divisibility theorem.

[Registered problem](https://lefttosolve.com/p/BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R2.H1) · [Primary paper](https://manvirjaswal.github.io/papers/x5-y3-zp/jaswal-x5y3zp.pdf)
