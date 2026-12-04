# Complete prime-power proof candidate

Updated:2026-12-04T20:57:00Z. Status: source complete, UNVERIFIED pending a clean Lean receipt.

The212-declaration aggregate now includes

  Fleet661.prime_power_ringProductPalette_card_mul_bound

with the exact finite-ring statement

  for every prime p, exponent e>=0 and finite A,B in(ZMod(p^e))^2,
  |A|*|B| <= (p^e)^2 * |ringProductPalette(A,B)|^2.

The proof starts at the singleton ring ZMod1. At a successor exponent it reduces the common coordinate strips to the previous quotient, using an explicit scale embedding and upper-digit injection. The generic zero-point-fiber theorem splits the palette into unit and nonunit values and uses the common-strip theorem for its inside contribution. The generic all-mask theorem then handles rich projections, crossed strips and translated point fibers. No separate two-level descent is used.

The added instance-independent membership theorem exposes the palette as an existential relation. It avoids mismatches between the internal classical equality decision in its noncomputable definition and equality decisions supplied by image theorem statements. The adapter to the older crossProducts definition explicitly retains that definition's Fact-prime parameter.

All source bodies are present and the source-token guard finds no placeholders or custom axioms. This is not compiler acceptance: the full manifest and axiom audit must pass. The exact Erdos661 real-plane asymptotic still has one pending proof hole. The weighted finite transport and arbitrary-correlated CRT steps are ordinary mathematical proofs but are not yet Lean-verified. No upstream solved-root submission is authorized by this candidate.
