# Registered common-open reduction squares

The coefficient-map construction now accepts every characteristic-five target field. Its existing surjective entry point follows from the same construction. This allows reduction into an algebraic closure of the finite residue field while retaining the actual generated common-open rings.

FiveRegisteredReductionSquares.lean assembles the registered chosen roots, coefficient-compatible finite-order lifts, reciprocal Frey functions, actual common-open restrictions, coefficient reduction, and the two complete ring-homomorphism squares. Both squares use the same common-open ring and the same reduction map. The tame multiplier is the negative of the reduced specified square root of minus one, matching the reciprocal chart conjugation.

The theorem derives the reduced polynomial, faithful polynomial evaluation, and every coordinate relation from the registered constructions. Its remaining coefficient inputs are supplied by the paired finite-Galois support theorem. Connecting those inputs on the explicit complete integral closure is the next assembly step.

The three added theorem audits await native checking. The earlier 225-module source remains pinned independently to native run 48268326507.
