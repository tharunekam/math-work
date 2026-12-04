# Checkpoint fifteen — checked projections, integral covers and direct pairing inputs

**The original Erdős 677 conjecture (JSP-000550) is open.** No original solution, verified full Lean target, Justin submission, acceptance, prize, or upstream merge is recorded. The two previously completed length-five product ratios are 4/3 and 3; 3/2, 2, 4, 6 and 12, and the arbitrary-length problem, are not settled. This checkpoint advances one claimed research lane.

## Two Lean kernel results

For positive lengths k,l and separated natural intervals (n,n+k], (m,m+l], the gcd of their LCMs divides the LCM of the difference block and the LCM of the sum block. The formal statement uses the intersection of these two constraints: the common part divides gcd(M(m-n-k,k+l-1), M(m+n+1,k+l-1)). There is no assumed divisibility between the original LCMs. The accompanying iff theorem identifies divisibility of the common part with divisibility of every cross-gcd. Its proof selects an owner in each block for each prime power. Subtraction and addition then transfer that divisor to the two projected blocks.

DoubleProjection.lean was accepted by Lean 4.33.1 with its direct Transport prerequisite recorded by source and compiled-object hashes. ExactPairingJacobi.lean independently certifies the actual good-ideal Jacobi symbol of checkpoint fourteen to be -1, against Mathlib's mathematical jacobiSym. A generator expands the 120-digit norm calculation into short reciprocity steps; Lean checks the steps and final sign. The proof prints its axioms. Only propext, Classical.choice and Quot.sound appear; oddness of the norm uses no axioms. This does not formalize the preceding number-field reduction to the integer symbol. The lane has 30 successfully kernel-checked research files; the original theorem is not among them.

## Coefficient two: exact integral models and positive search controls

The preceding [compact models and projection review](COMPACT_AND_PROJECTED_REVIEW.md) checks three invertible binary-quartic maps. A further nonzero square scaling makes each of the three covers integral, preserving its binary parameter and scaling its ordinate. The greatest absolute coordinate in the integral basis is now 6823, 14188 or 10444 respectively. An independent replay verifies all 15 coefficients, integrality, the rescaling witnesses and the three heights. For the common elliptic search model the three returned points have exact known-subgroup identities; there is no new independent point. The zero matching pairing at checkpoint fourteen does not prove a full rank bound.

## Coefficient six: the norm and the actual pair

The [oriented norm review](ORIENTED_AND_SEARCH_REVIEW.md) checks both norm substitutions and the product decomposition into 14 factors, including the square correction. Explicit points on the 14 reciprocal conics would recover the original point by the stated formula. No such full set of witnesses is known.

The submitted direct-pair calculation was independently reconstructed in PARI. It checks the invertible coordinate transformation from g304, the second quartic for the h40 class on E43 and the identical normalized invariants. A second reader checked all ten serialized 16-entry coefficients and the base field polynomial in the Magma input against that exact reconstruction. The public Magma run reached the requested Cassels–Tate call; its server truncated the verbose output and timed out at 299.4 seconds. It returned no bit. The auxiliary discriminant-576 norm run separately timed out at 299.3 seconds. Both visible transcripts and exact input hashes are retained. Neither timeout establishes insolubility or a pairing value.

## Projected prime support at length five

The 108 auxiliary models and 264 identities certify the height and matching argument reviewed above. In the coefficient-two and coefficient-six cases, sixteen designated projected sites contribute large excess prime powers. At least ten selected bases are absent from the original common LCM, and at least 41 distinct prime bases occur in the projected union. This is compatible with equality of the original LCMs: the projected intervals introduce other integers.

## Evidence and priority

Six independent CAS/Python replays compared complete stdout byte for byte with the frozen outputs and required success, no stderr and unchanged hashed prerequisites. The exact two Lean receipts, axiom output, prerequisite provenance, separate direct-input comparison, source manifests and reproducible archive accompany the commit. The priority audit records an existing external partial approach and three closed unmerged official PRs matching the bounded search; that search is not a global exclusivity guarantee. The official catalog identifies this entry as open, without a Lean proof, and not currently eligible to claim. Working on the mathematics does not confer a cash award. The paired operations lease and public issue 59 retain coordination within the fleet.
