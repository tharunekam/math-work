# Analytic dependencies of the prescribed-index argument

The W39 compiler uses Lean 4.33.1. The formal-conjectures manifest at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 selects Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, dated 2026-08-21. The observations below distinguish declarations present in that tree from independently maintained proofs. External sources were inspected and have not been compiled against the W39 pin.

## Polynomials and quadratic characters

The pin supplies `quadraticChar_card_sqrts`, `quadraticChar_sum_zero` and the Gauss identities `gaussSum_sq` and `gaussSum_mul_gaussSum_eq_card`. These Gauss sums multiply one multiplicative character by an additive character. Neither the relevant pinned modules nor its Mathlib import index identifies a general square-root estimate on a quadratic character evaluated at a squarefree polynomial.

A separately maintained Bombieri–Stepanov proof at math-inc/RiemannHypothesisCurves c99880dff2a087d59147ab832074379ac28f7e68 supplies `riemann_hypothesis_hec`. For a non-square polynomial after extension to the algebraic closure, of degree d ≥ 3 in a field of size q > 6d, it bounds the deviation of the affine point count of y²=f(x) from q by 5d√q. Its #print axioms is embedded, and a textual review of all ten Lean files found no sorry, admit, axiom declaration, or native_decide. The project uses Lean 4.26.0-rc2, Mathlib d5c9558e75342a10d6321e6a8c798a14f68ae23c. For odd characteristic the square-root counting identity gives the character sum from this bound. Degree two requires the separate elementary quadratic-sum identity. This external bound suffices where the analytic proof needs O_d(√q).
 
[Root-counting and quadratic characters at the pin](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean) · [Pinned Gauss sum statements](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/GaussSum.lean) · [External curve theorem](https://github.com/math-inc/RiemannHypothesisCurves/blob/c99880dff2a087d59147ab832074379ac28f7e68/RiemannHypothesisCurves/RiemannHypothesisHEC.lean)

## Upper-bound sieve

The pin supplies `BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius` and `BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq`. Their conclusions concern the main term and the error in a chosen sieve. Instantiating two linear forms with a uniform absolute constant requires additional estimates.

The external proof `OAI.Ostmann.prime_set_support_sieve` (openai/math 3344da59991ed94f9ba711217b29c1d760badfa6, Lean 4.34.1) permits an arbitrary finite set of primes, an arbitrary nonempty allowed set S_p for each prime, an interval with integer start J and length H, and a nonempty subset A contained in the allowed residues. For 1 ≤ Q it bounds the sum over subsets U with product at most Q of ∏(p/|S_p|−1) by (H+Q²)/|A|. Its proof invokes the proved `publishedAdditiveLargeSieve`. This is precisely the general interval sieve from which the two-form result follows. The remaining steps include the Euler-mass truncation and comparison, Mertens estimates and finite exceptions when one form equals a sieving prime.

[Pinned Selberg sieve](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/SelbergSieve.lean) · [External arbitrary-support theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSetSupportSieve.lean) · [Reduced-fraction large sieve proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann/Preliminaries/AdditiveSieveProof.lean)

## Prime number theorem for a fixed progression

The pinned `Mathlib.NumberTheory.LSeries.PrimesInAP` proves Dirichlet infinitude, and its `ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound` gives the precise one-sided residue bound (φ(q)(s−1))⁻¹−C. This implies the expected normalized count as a lower bound on the limsup by partial summation. The positive *lower natural density* argument uses a prime count on the relevant scale for every sufficiently large X.

Upstream added `Mathlib.NumberTheory.LSeries.WeakPNT` at 99fb99cb24fb9e339255260a2090c4770563fa43 on 2026-11-11, after the W39 pin. Its `Nat.isEquivalent_card_prime_modEq` states for fixed q ≠ 0 and a coprime to q that the prime count up to x in that class is asymptotic to x/(φ(q) log x).

[Pinned progression results](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean) · [First upstream PNT-in-AP version](https://github.com/leanprover-community/mathlib4/blob/99fb99cb24fb9e339255260a2090c4770563fa43/Mathlib/NumberTheory/LSeries/WeakPNT.lean)

## A support estimate using degree-one primes

For T fixed shifts take L=4T and K=Q(ζ_{2L},u), with u^{2L}−u^L−1=0. At a degree-one prime above p outside a finite exceptional set, α=u^L and β=−α⁻¹ are distinct L-th powers in the prime field. The reduction of ζ_{2L} has order 2L, so L divides p−1. Both characteristic roots raised to (p−1)/L are one. The Fibonacci sequence therefore has period dividing (p−1)/L, and the union of its T translates has size at most T(p−1)/L. The rational primes obtained this way have divergent reciprocal sum. The logarithm of ζ_K diverges at one by its positive simple pole, the prime-power terms with exponent at least two and prime ideals of residue degree at least two stay bounded there, and there are at most [K:Q] ideals over each rational prime. This support result suffices for the CRT contraction on a divergent family of primes. The stronger claim about every sufficiently large good prime still needs the polynomial character sum proof.

The W39 file `FibonacciSplit.lean`, blob ef8968cce5a4852ee0b0df450b8acc5a8becad95, proves the finite characteristic-root to support implication. The number-field divergence and analytic assembly are separate. The pin already proves the positive Dedekind zeta residue and its one-sided pole.

[Pinned Dedekind zeta residue](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/DedekindZeta.lean)
