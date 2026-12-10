# Reading and reproducing the compact Erdős 64 classification

This guide applies to the 468,138-byte H2 candidate in research commit `5b238baf4609ddf631eb40a35121099b8c1d1e44`. Its Git blob is `7a261d6330376b6a5b3811696a749cf617b3c49f` and its SHA-256 digest is `943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2`. The line numbers below refer only to that source. Verification outcomes belong to the checker receipts.

## Start with the last theorem

At line 8303, `OMA.solution` has the registered reduction's exact `H2` type. Read `join_replay` at 7934 first. It uses two claims. Under the assumption that neither color contains a distant five-clique, `has_start` at 8034 transports a valid incidence relation to a relabeling that contains one of 174 finite incidence patterns. The theorem `exhaustive` at 8246 rules out every such completion. Thus one color has a distant five-clique. The theorem `three_models` at 7923 handles either choice of color and returns the required support under permutations and optional transposition.

## Follow the three geometric cases

1. **A distant five-clique exists.** The five centers have 15 incident lines and leave 20 transversals. The other 30 points are represented by two lifts of the 15 edges of the Petersen graph. A choice of sheet origins on a spanning tree leaves six shifts to determine. The proof of `six_bits` at 1958 checks that the seven necessary route constraints force all six shifts to vanish. Then `split_cover` at 2039 and `classify_split` at 1434 reduce the problem to 18 mate systems. The theorem `table_for` at 2587 verifies the maps from the three models. The two injectivity results at 2081 and 2139 supply actual permutations in `classify_five` at 2625.
2. **All point counts are at most one on both sides.** The count for a point and a line is the number of points on the line distant from that point. The identity `counts_equal` at 2953 relates it to the dual count. The lemmas at 2960 and 2969 supply the lift of an edge and the independence obstruction needed for a strip with seven rungs. The theorem `seven` at 3795 constructs it, `seed_of_projection` at 3967 turns it into one of four initial tables, and `replay_seven` at 5286 excludes them under the no-clique hypothesis. Thus `Avoid.pair` at 5314 supplies a count of at least two.
3. **Some count is at least two.** The theorem `normalize_trees` at 5792 labels the radius-three trees from opposite roots. In the short case the initial leaf on each side coincides with a depth-two vertex of the other tree. The remaining cross-edges form a partial matching. Contract sibling pairs to obtain a six-by-six Boolean matrix. Each row and column has degree at most two. The lower bounds on the total are 8 in the short case and 11 otherwise. The short case has further forbidden positions. See `cross_degree`, `cross_sum` and `cross_path` at 7040–7089. The theorem `classify_unbased` at 6875 supplies one of 174 representatives up to allowed permutations and transposition. Theorems at 7979–8047 move the actual labels into position, assign fourth-level vertices and prove that every required entry of the resulting table occurs.

## Check the finite certificates

The nonbinary search represents a state by its required and forbidden edges. Inspect `Tree.check` at 7802 and its inductive soundness proof `Tree.reject` at 7816. The theorem `accept_sound` at 7902 applies soundness to the decoded tree. A malformed trace cannot close a state merely by decoding. It must still pass the recursive Boolean check.

The list `starts` at 8055 is computed by mapping `packedSeed` over `List.finRange 174`. The proof of `attach` at 8064 combines a checked prefix with a proof for the remaining list. Every prefix is checked by the Lean kernel. This links the classification and the search directly, without relying on the search program or a separate list of graph inputs.

## Reproduce the candidate

Run this from the root of a checkout of the research commit above. The assembler writes the Lean file and a manifest of the source hashes.

```bash
set -euo pipefail
out=$(mktemp -d)
name=Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean
python3 verification/session-a615/seven-distance/stock/proof.py "$out"
cmp "$out/$name" "verification/session-a615/submission/$name"
test "$(git hash-object "$out/$name")" = 7a261d6330376b6a5b3811696a749cf617b3c49f
echo "943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2  $out/$name" | sha256sum -c -
```

Only the Lean file goes in the upstream `proofs` directory. Preserve the registered prerequisite blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`. In a fresh upstream checkout with `OMA_FC` pointing at the prepared formal-conjectures tree, run the following in the same shell.

```bash
cp "$out/$name" "proofs/$name"
OMA_FC="$OMA_FC" bash tools/check.sh "proofs/$name" "$out/verdict.json"
cat "$out/verdict.json"
```

The target environment uses Lean 4.33.1 with formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Stock acceptance requires exit status zero and an accepted verdict. The conditional one-file pilot establishes a different theorem and cannot substitute for this check.
