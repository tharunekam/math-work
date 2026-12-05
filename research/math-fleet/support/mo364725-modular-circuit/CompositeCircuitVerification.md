# Composite circuit: exact source and verification checkpoint

Existing cleanup owner mo364725-modular-circuit-20261205t1439z, generation 1, operations revision 2520, lease 2026-12-05T17:38:23Z. The unrestricted original remains W112 generation 2. No new claim or signed RETURN.

## Failed native receipt and repair

Downloaded the actual native archive for 47534742437, job 145719546744, artifact 15941277333. Independently computed ZIP SHA256 06e1d7594aceb8cf512ce6abafe58de3515066c46cbf0e18ad879a82e15bc016, matching the GitHub digest. The eight archived files include ModularCircuit.log, ModularCircuit.json, sources.json, canonical.json, canonical.log, cache.log, results.json and lean-version.txt. Its direct module exit code is 1; stdout SHA256 ebf10cdb4e38a823c9b504575c2125ec64ab0cad761f43268ed5a08ade5a34c1. Lean 4.33.1 aarch64, 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The worker source hash was f6fb6d037ce0cdfef10311480850423f5463991925d79609f65014024bb669ad. Canonical d314939e40a7987218d7041dba0cf77aa8226ec8, statement blob 94f33fe0d27ee2528a59907c08ccc93217e8ae62. This is a failure receipt, not a successful axiom audit.

Verified the old blob 15115beb56367749aa0df3470bf624450996bfdc and branch head before applying every hunk of W112's immutable patch eae3785cdcd9df9be62ae45878d640041990411d:research/math-fleet/workers/w112/gen2/support-review/ModularCircuit-47534742437.patch, with exact context and hunk counts. The repair is 232148a033cb0b2f7798dfe508080b39584cac5c, blob fc8e7f277c9ba3b11d1860e58727b5186bb2b5e3, strict run 47541736282, job 145741292915.

## Three additional candidate exports

Source e10d2f1b8a6078de54deba6e867e980ad2ef99f9, blob b7146b01317a3c511e19b4f9abf2cd834fe5d3e8. All 16 original theorem declarations are retained; three are added. The exact existing strict checker triggers on this source, run 47541892259, job 145741782144.

- det_zero_of_kernel_bezout: for a commutative ring, a square matrix M with a kernel vector a and weights w with sum(w_i a_i)=1 has determinant zero. The adjugate identity annihilates each det(M)*a_i; multiplying by the weights and summing proves the determinant is zero. There is no field or prime assumption.
- composite_minor_of_modular_kernel: for an integer rectangle of full rational column rank with such a modular kernel vector over ZMod d, choose actual independent physical rows. Nonzero rational determinant gives nonzero integer determinant, and row repetition is impossible. The adjugate argument proves the entire d divides that integer determinant, not merely some prime factor.
- composite_support_minor: an integral relation supplied with its explicit integral Bezout certificate is restricted to the exact nonzero support modulo d. The removed summands vanish in both the matrix relation and Bezout sum. If that support is rationally independent, the resulting minor uses precisely those actual columns and some actual physical rows. There is no ambient saturation or asserted equality of intrinsic and displayed modular ranks.

These are candidate Lean proofs pending direct native checking. In the final theorem primitivity is expressed as the existence of the displayed Bezout weights, not an asserted automatic proof of that existence from arbitrary input coefficients. The physical minimum-order bounds remain explicit external assumptions. If a nonzero physical minor divisible by d requires order h(d), this theorem implies the nonzero support has at least h(d) columns, whenever the support is rationally independent. That is exactly the generic composite step used in the parent's restricted rank-eleven argument.

## Concrete algebraic sanity checks

Take the integer matrix with rows (3,0,-1) and (0,2,-1) and relation a=(2,3,6). Its columns form a rational circuit, the relation is primitive since -2+3=1, and the reduction modulo 6 has support consisting of the first two columns. Neither surviving entry is a unit modulo 6. Nevertheless their diagonal minor has determinant 6, divisible by the entire modulus. This demonstrates why a field-only or unit-entry-only lemma would be too weak. Conversely the one-by-one matrix (2) and vector (3) give a nonzero modular kernel vector modulo 6, but determinant 2 is not divisible by 6: the Bezout hypothesis is indispensable. These are generic integer examples, not claimed simplex-boundary examples.

The pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 was independently inspected for Matrix.adjugate_mul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero and ZMod.intCast_zmod_eq_zero_iff_dvd. This is API review, not kernel verification.

## Next fence and receipt

Earlier guarded heartbeat 47534845044 completed successfully. A new exact-source guarded heartbeat is 47542011170, source workflow commit 21d8e2283fb677ac3f84390cf685af4ee0a01b81. Both strict checks and the new heartbeat were queued at last read. Await actual native source digests, logs and all 19 standard-only direct axioms on the expanded source, correct any diagnostics, then signed RETURN, parent acceptance and official completion. No unrestricted original result or publication claimed.
