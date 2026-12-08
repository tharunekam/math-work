# A uniform spectral congruence for fifteen diagonal entries

Let P(T)=T²−T−4. In the ordinary Paley fitting problem on seventeen vertices, each row has sixteen prescribed off-diagonal entries. Write X₀,…,X₁₆ for the free diagonal entries. For **every three distinct sites** i,j,k, the 12×12 determinantal ideal in the integer polynomial ring contains

$$34816\,P(X_i)P(X_j)P(X_k),\qquad 34816=2^{11}\cdot17.$$

This upgrades the single-triangle identity to all 680 three-sets. The group x↦ax+b of translations and square multipliers has six orbits on these sets. For each representative the following positive multiplier belongs to the integral ideal, using the indicated number of independently checked determinant combinations.

| Representative | Orbit size | Multiplier | Combinations |
|---|---:|---:|---:|
| 0,1,2 | 68 | 4352 | 3 |
| 0,1,3 | 136 | 4352 | 4 |
| 0,1,4 | 136 | 8704 | 4 |
| 0,1,6 | 136 | 2176 | 3 |
| 0,1,7 | 136 | 8704 | 2 |
| 0,3,6 | 68 | 34816 | 2 |

Each of the eighteen records specifies the seven ordered sites and deterministic pivot rule. For the chosen 326×326 integer coefficient submatrix, fraction-free elimination and exact back substitution give a rational row combination for the target. Clearing the common denominator yields the recorded positive integral multiplier. All 432 coefficients in the full ambient coefficient space are then checked directly, including the 106 coordinates outside the pivot set. Within an orbit, integer Bézout combinations of the recorded multipliers give the displayed gcd. The six orbit sizes sum to 680, and the verifier checks that the orbits are disjoint. Every displayed multiplier divides 34816. These facts prove the asserted ideal containment by actual polynomial identities; vanishing set interpolation and radical membership are unnecessary.

**Finite precision.** Let R=ℤ/pʰℤ and let every 12-minor of a fit vanish in R. This holds in particular when an integral matrix of rational rank at most eleven agrees with the prescribed off-diagonal entries modulo pʰ. Write e=vₚ(34816) and assume h>e. Order the seventeen p-adic valuations vₚ(P(xᵢ)) nondecreasingly, allowing infinity. The three smallest sum to at least h−e. Consequently **at least fifteen entries** satisfy

$$P(x_i)\equiv0\pmod{p^{\lceil(h-e)/3\rceil}}.$$

Here e=11 at two, e=1 at seventeen, and e=0 at every other prime. For p=2 or a split prime different from seventeen, each qualifying entry is in one of the two simple-root classes modulo the indicated power. The argument controls membership in their union. When two entries have P(xᵢ) units, all fifteen others satisfy the full congruence modulo p^{h−e}. When one such entry exists, at least fifteen entries satisfy it modulo p^{ceil((h−e)/2)}. These refinements follow by using the corresponding one or two sites in each triple. In contrast, over a general commutative coefficient ring the polynomial-ideal statement itself remains valid even when valuations are unavailable.

**Reproducibility.** Run `node verify-triples.js` next to `all-triple-recipes.json` and compare stdout with `all-triples.json`. The script verifies one integer combination per child process; for example, `node verify-triples.js --single 3 2` checks the last recipe for the (0,1,6) orbit. The earlier full 247,026-byte triangle combination is retained separately. These are exact executable arithmetic proofs of the displayed polynomial identities. The Ramsey-limit root remains open.
