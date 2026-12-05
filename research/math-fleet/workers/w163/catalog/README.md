# Signed blocks of triples

This module supplies a finite counting identity for work on the two-colour, 3-uniform Ramsey endpoint of Erdős 161(i). W60 had already reduced the density classification to a growth question for the ordinary diagonal triple Ramsey number. No asymptotic improvement follows from the counting identity by itself.

Take a finite set of blocks C. Each triple t has a block c(t) and a prescribed Boolean sign s(t). Each orientation o assigns one Boolean bit to each block. The triple colour is o(c(t)) XOR s(t). Inside a fixed k-set, two triples with the same block and different signs force both colours under every orientation. When all signs within each represented block agree and k is at least three, exactly 2 times 2 to the number of unrepresented blocks orientations are monochromatic there. To recover an orientation in this class, choose the common colour and arbitrary values on unrepresented blocks. Those choices force the value of every represented block.

The Lean declarations `orientation_count`, `first_moment` and `triples_first_moment` express this as an integer cardinality identity. Summing over all k-sets gives the sum, over all orientations, of the number of monochromatic k-sets. A strict bound below the number of orientations ensures one orientation has none; see `choose_avoiding_orientation`. The explicit k-set specialization uses one global partition and one global sign function for every restriction and needs only a finite host ground set. It does not assume uniformity of the number of represented blocks.

The separate declaration `collision_cover_bound` sums over the footprints of designated opposite-sign pairs. A footprint u can lie in exactly choose(N−|u|,k−|u|) k-sets when |u|≤k. Overlapping footprints can count the same k-set more than once. This uses Mathlib's existing `Finset.card_filter_powersetCard_subset` and `Finset.card_biUnion_le`.

Disjoint pairing as a blocker is a classical positional-game idea. The least-two-vertices block choice encounters the Erdős–Rado focusing obstruction described independently in the worker's `audit/ordered_pair_stars.md`. A new asymptotic conclusion would require a sign/block system meeting a genuinely stronger bound. The code here does not provide such a system.

## Verification

Run `check.sh` with Lean 4.33.1 and the package directories of the pinned checkout. Set `W163_LEAN_ROOT` to the Lean installation and `W163_PACKAGES` to the Lake packages directory when these differ from the worker's paths. Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. The script emits the compiler version, stdout including declaration axiom lists, stderr, exit status and SHA-256 values.

## Fork census

`fork-prefix-batch.json` captures the inspected submission-fork snapshot. It contains all branch names and commit IDs, the corresponding root and directory tree IDs and exact filename-prefix matches. Every fetched raw Git object was independently rehashed. The census does not by itself decide whether similar earlier mathematics appears under other names.
