# Universal modular proof: first formalization stage

Status: UNCOMPILED candidate; 106 earlier declarations remain the authoritative verified set.

This candidate adds 43 declarations with complete proof bodies: generic two-pin determinant injection and the prime-power opposite-axis case; exact product-fiber counts with at least one unit coordinate, including zero product; coordinate-slice injections, restricted unit-palette bounds, and exhaustive residue-projection classification.

The ordinary universal modular theorem is complete and independently reviewed in audit/universal-residue-palette-theorem.md. Its complete Lean induction is not yet assembled. Remaining steps include quotient descent and exact lift cardinalities, summing the outside unit-coordinate fibers over the palette, translation/symmetry adapters, and induction assembly.

Source contributors: lean_environment (two-pin and unit-fiber candidates), claim_audit (slicing and projection candidates). All 43 names are explicitly listed after the 106 accepted declarations in checker/manifest.json. The source contains no proof placeholders. The exact Erdos661 root still has one pending hole and is not submission-eligible.
