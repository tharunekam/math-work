# The 539-generator C298 chamber with inner facet 4

The first original apex is 541, the outer facet is 8, and the second apex is 11476. The full-dimensional subpyramid over inner facet 4 has 539 primitive original generators. Every normalized weighting in that subpyramid admits an unordered sparse half of energy at most \(1/50\). Equality is attained precisely by complete balanced pentagons on the occupied sites.

The new certificate covers 4,482 terminal regions using 17,605 rational physical selectors. The exact Python replay verifies every capacity, half mass, and all 2,057,063 polarized positions. The original pulling tree includes 1,843 subdivisions and 1,779 inherited regions, whose earlier certificates are identified by their actual facet labels. Its first new apex is original generator 11472. An independent equality pass removes every nonpentagonal potential equality face with 1,931 additional physical half selectors.

The files `pole-298-4-physical.json.gz` and `pole-298-4-equality.json.gz` contain the checked tree and selectors. Run `verify-pole-298-equality.mjs` with the equality packets for inner regions 20, 6-apex50, 7, 41, 21, 39, 1 and 4. It regenerates the original price cone, checks the true exposed facets of every pulling node, and recomputes equality supports and all quadratic inequalities. This completes twelve of the original thirteen inner regions of the first outer facet 8; the remaining inner facet is 40.

The compact replay in `verify-pole-298-dependency-child.py` checks the compressed source directly against the original 14,367-ray table and the SHA256-bound eleven-child receipt. Its 287 maximal candidate equality supports all close. This path verifies the new case independently while reusing the already certified prerequisites.
