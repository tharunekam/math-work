# Replaying the nine- and ten-site Erdős 132 result

The two public declarations are `Erdos132.NineTenComplete.classify` and `Erdos132.NineTenComplete.nine_and_ten`. The first classifies realized four-colour distance patterns on nine plane sites up to embedding and relabelling. The second states that every nine-site Euclidean set has at least two rare distances and every ten-site Euclidean set has at least five realized distances and at least two rare distances. “Rare” uses the project's original threshold of at most the cardinality of the entire set in unordered pairs. No assumption of general position, convexity, algebraic coordinates or prespecified palette appears in the physical result.

## Proof dependencies

A distance colouring records which edges have equal squared lengths. Restricting to a subset preserves realizability. The early kernel covers all 5,376 rooted extensions to five sites and all 275,456 extensions from the 269 retained five-site parents to six. Its six-site coverage theorem says that every realized six-site colouring contains a nonexcluded catalogue root. The six-site algebraic obstruction kernels reject 4,835 specified roots. For each of the 111 surviving roots, the rooted extension certificate checks compatibility of the three additional vertices. The global classification leaves four labelled nine-site codes. These are combinatorial models of distance equality, so the conclusion accounts for permutations of sites and length labels. The finite classification and the transport back to actual Euclidean sets both run in Lean.

The nine-site frequency budget reduces the case of at most one rare distance to at most four realized distances. The four model histograms instead supply at least three rare distances in that case. At ten sites the checked deletion invariant rules out a four-distance realization. If only one distance were rare with five lengths, the diameter would be unique and the other four lengths would occur eleven times each. Erasing either of its two endpoints leaves a nine-site pattern with degree two at every site in each remaining colour. Comparing its rows after swapping the endpoints forces the eight common sites onto the perpendicular bisector. Eight collinear sites determine at least seven distances, contradicting the shared four-colour spectrum.

## Reproduce the internal calculation

Use git, gh with read access to the archived workflow artifacts, Python 3.11+, tar, zstd, and the project's stock Lean installation. Work in three directories and choose a new output directory. The replay restores the exact thirteen ZIPs, checks their source and asset identities, validates their inner inventories, cross-checks the 617 independently recorded indexed obstruction sources and compiles the four public consumer files. The source checkouts are the W50 worker at `6e8fa2541f4853486857130c5bc82f5bd4694909` and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Load Mathlib from the latter's pinned manifest with `lake exe cache get Mathlib`. Within the folder containing the standalone script, run:

```bash
python3 nine_ten_replay.py replay /abs/math-work /abs/formal-conjectures /abs/new-check
python3 nine_ten_replay.py sources /abs/new-check > source-inventory.json
python3 nine_ten_replay.py targets /abs/open-math-agents --ref origin/main > target-obligations.json
```

The first command exits zero only after the two actual Lean declarations pass and their reported axioms lie in `propext`, `Classical.choice`, `Quot.sound`. It uses the release record and actual source through the pinned Git checkout. The second inventories import reachability from the physical endpoint by source, emitting any missing source modules and their dependency names for follow-up. The third reads every committed Erdős 132 reduction and its unfurled `Hk` body directly from a single upstream tree. Its proof-presence field records a directly present proof file. The live desk, open PRs, pending signed batches, and recursively solved alternative reductions must still be checked for any proposed child.

The early provider's 349 exact sources and the corresponding compiled objects are attested independently at `869508c9886ea1c100cad948904b024d30efac72` in `certificates/receipts/original-early-six-final-attested.json`. The 111-root conventional object import, including the checked source hashes and receipts of 1,955 private modules and all 7,893 compiled object facets, is also preserved at run 47557699978, archive 15967884657, ZIP SHA-256 `e4bb9ce4fc1a7df07d7e03a7aa637c19a0f5931c318299d65d5aa4425f8b5aed`. This complete private archive occupies one of the thirteen official release slots. The six original, Git-backed numerical ZIPs in the producer commit supply the corresponding literal private Lean source files. GitHub Actions archives have expiration dates. After expiration this compact replay requires recreating each missing producer from its exact source, or restoring an independently preserved byte-identical archive.

## Conditions for an upstream file

At upstream `784f2aa9bce649550c37332609676b17e003383e`, `tools/lint.py` sets a default maximum of 512 KiB, with no Erdős 132 entry in `tools/large_proofs.txt`. A signed reduction child takes the parent reduction's module as its first import. Only Mathlib imports may follow. The proof entry point must have that child's exact proposition. The stock checker enforces a 30-minute limit on compiling the actual submitted proof. The thirteen-archive replay is separate research evidence. A submission must carry its own complete ordinary Lean proof with no worker-module imports or precompiled external objects.

The six-site early witness table alone contains 2,203,648 uncompressed bytes and 443,508 XZ-compressed bytes. Base64 encoding that one compressed input would require 591,344 ASCII bytes, before any Lean definitions, decoding proof, obstruction certificates, or geometry. This rules out that transport format under the default cap. A verifiable compact source would need smaller witnesses or a symbolic coverage proof, for example grouped obstructions on small induced subgraphs with a kernel-checked decision tree and an embedding at every rejecting leaf. Every finite branch and geometric rejection still requires Lean evidence. Store untrusted tables solely as data and verify them with a proved Lean interpreter or closed kernel computations.

Fresh upstream declarations bounded only below by eight or nine, universal statements over convex polygons, and all-cardinality divergence assertions extend beyond these two exact cardinalities. Before publishing, inspect the full target and all of its canonical prerequisites and run the actual stock commands on the proposed file from the exact upstream commit:

```bash
python3 -I tools/lint.py proofs/CHILD.lean data/catalog.json
tools/check.sh proofs/CHILD.lean verdict.json
```

The previous release restored all thirteen providers and compiled the conditional geometric theorem, then a bare import of the last module required ProjectionR5359. Run 47653481868, job 146094524207 uses the full private archive listed above. The upstream eligibility pass at 784f2aa9bce649550c37332609676b17e003383e checked all 14 committed reductions and all 32 exact child statements (run 47639566022, job 146050597835, artifact 15989857191). None of those targets is an assertion confined to the exact cardinalities nine and ten.
