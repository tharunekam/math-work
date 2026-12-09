# Independent review of the finite-cover certificate pilot

The reviewed framework preserves one budget unit for every selected profile and allows each unused unit to cover two arbitrary remaining positions. Selected labels are injective. The mathematical branch argument preserves these exact conditions.

The inclusion branch uses the selected set with its chosen profile erased. Its covered remainder equals the original covered remainder. The equation between selected cardinalities, together with the original budget inequality, proves the required equality of natural-number subtractions. The exclusion branch retains the selected set and removes the unselected choice from the allowed profiles.

The capacity argument bounds the total covered positions by the sum of profile capacities and the free-pair allowance. Each selected label contributes its nonnegative excess weight once. A threshold of at least two covers the free-pair allowance. The finite-support version also permits repeated weight entries because their values are aggregated by label before the support sum.

The bitset checker permits its full-profile cardinality test to succeed before computing the residual intersection. The inequality between that intersection count and the full profile cardinality justifies this shortcut. Boundedness of every concrete mask supplies the required equality between the sparse count and the truncated finite universe.

## Concrete replay

The replay reads the exact Lean source arrays and declarations. It independently verified all 5,148 bounded profiles, 16 label masks, 84 selected-profile masks and 84 singleton masks. The first certificate module contains 34 strict capacity leaves and 30 inclusion/exclusion branches. All 172,296 active profile-capacity inequalities passed. Every branch's two referenced premises have the required exact universe, allowed set and budget.

An additional exhaustive six-position model checked 131,072 states over all two-profile masks, equal and distinct labels, all allowed subsets and budgets zero through three. All 87,188 applicable branch implications and 130,782 capacity bounds held. Explicit controls exercised repeated-label rejection and the full free-pair allowance.

The source hashes and per-node observations are recorded in the accompanying JSON. Run `node independent-certificate-audit.cjs` from this directory to reproduce the finite checks. The Lean kernel verification is queued in native run 48264763818.
