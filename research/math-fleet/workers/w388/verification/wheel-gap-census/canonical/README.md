# Turning a positive wheel gap into the canonical covering predicate

For a finite list of primes with product P, assume every start+m for 1 ≤ m ≤ H fails to be coprime to P. Some listed prime then divides start+m. Choose one common residue c=(start+H+1)P−start. We have H≤c, and subtracting start+m from the displayed multiple of P proves that the same prime divides c−m. Thus all the congruences use the same c. This construction needs no problem-specific search and applies to any directly verified nonunit interval.

PrimeProductCover.lean implements this argument using Lean core. Finite73.lean checks the prime list, its product, and all hypotheses using the independently compiled q=73 gap theorem. Its exact conclusion is a concrete covering of the whole interval 1 through 189 by primes at most 73. Both modules use at most propext and Quot.sound.

Canonical73.lean translates that exact witness into the project's original Green46.IsCoveredByResidues 73 189 and concludes 189 ≤ Erdos687.Y 73. Its source imports the original FormalConjectures.ErdosProblems.«687» module at the pinned revision. The core and finite witness have passed local kernel verification. The full original-module wrapper requires its own FormalConjectures environment acceptance before it is described as checked.
