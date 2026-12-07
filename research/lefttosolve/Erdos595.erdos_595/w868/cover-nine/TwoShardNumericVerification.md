# Two-shard numerical verification (prepared, not yet kernel-verified)

The production target is the finite numerical statement
\(\forall k:\mathrm{Fin}\,14664,\ \mathrm{Result}\,(\mathrm{table9}\,k)\,(28-\mathrm{edgeCount}(\mathrm{table9}\,k))\).
It is not the nine-core catalogue completeness theorem, the minimum-edge theorem, or the original infinitary Erdős problem. Each remains separately accountable.

The production plan uses 573 adjacent intervals of 1–32 cores, split between index 6,874 and 6,875. The left producer checks 300 source batches on [0,6875); the right producer checks 273 on [6875,14664). The existing word generator proves every individual core and its literal table lookup. Each producer then checks a binary tree of ordinary Lean imports, ending in a theorem of exactly the shape:

    (k : Fin 14664) → lo ≤ k.val → k.val < hi →
      W868.NineMasks.Result (W868.NineCatalogue.table9 k)
        (28 - W868.NineMasks.edgeCount (W868.NineCatalogue.table9 k))

The inequality hypotheses are present on both partial theorems. The final production join eliminates them by case distinction at 6,875, using the natural lower bound and the Fin upper bound. Only that complete join exports W868.NineMasks.all_cores in W868Draft.NinePositiveVerified. The canary instead joins [64,65) and [65,66) and exports W868.NineMasks.JoinCanary.checked_64_66 *with both range hypotheses*. It cannot establish coverage outside those two indices.

## Three-job protocol

Use the same Git commit, workflow run and attempt, operating system, architecture, Python 3.12 and Lean 4.33.1 in all three jobs. The two producer jobs have independent fresh directories. In the following commands, DRIVER is research/math-fleet/workers/w868/experiments/nine_word_shards.py in the evidence checkout. Use canary first; replace canary with production only after its transfer and import checks pass.

    python3 "$DRIVER" build --evidence evidence --out-dir out-left \
      --preset canary --side left --jobs 4 --object-mode public
    python3 "$DRIVER" build --evidence evidence --out-dir out-right \
      --preset canary --side right --jobs 4 --object-mode public

Each producer prints and writes the SHA-256 of its completed bundle to the GitHub Actions step output bundle_sha256. Give the two producer jobs separate job outputs, copied directly from their respective step outputs. Upload the corresponding shard-left.tar.gz and shard-right.tar.gz as separate artifacts. Preserve each job's receipts as diagnostic evidence even on failure. No producer writes a passing bundle until all its source modules, including its typed interval root, pass the strict source-bound checker.

After both producer jobs succeed, download their bundle files in a third fresh job. Supply LEFT_SHA and RIGHT_SHA from the producing jobs' trusted outputs, independently of the downloaded archives. Do not compute these expected values from the downloaded files themselves.

    python3 "$DRIVER" join --evidence evidence --out-dir joined \
      --preset canary --left downloads/left/shard-left.tar.gz --left-sha256 "$LEFT_SHA" \
      --right downloads/right/shard-right.tar.gz --right-sha256 "$RIGHT_SHA"

The join checks the external digests, every inner file, every module's source and stdout, exact axiom reports and compiler command, and every imported object against its original compiler receipt. It requires identical public objects for shared module names, matching provenance and source hashes, exact complementary intervals, and the same proof policy. A fresh Lake project then compiles the typed join. A second, traditional Lean file imports that module, typechecks the exact result signature and prints its axiom dependency list. Both checks must exit zero. The join re-hashes the imported objects afterwards.

Public-only transfer is an optimization **being tested** by the canary. If either ordinary import requires companions, rerun both producers and the join using matching --object-mode all bundles; these include only compiler-receipt-bound private, server and IR artifacts. If two independently compiled common objects disagree, the join fails rather than selecting one silently. The join requires both producers from the same hosted run and attempt; do not mix artifacts from a partial rerun.

The graph stage still needs W868Draft.NineCatalogueStage9Coverage and the separate pinned Mathlib closure. The final numeric receipt sets graph_result_verified to false for both presets.

## Timing plan and limits

The positive certificate contains 14,664 ordered records, 34,075 weighted nodes, 182,901 weighted entries and 106 pivot nodes. The 573-batch schedule is derived from measured single- and paired-core module times and provisional coefficients for uncommon constructors. All batches are contiguous; no batch exceeds 32 cores; 42 high-cost pivot records are isolated. Its compact JSON SHA-256 is 988db07e54f772ef27517e108f1f06b1b3c177c2092f4fff8b8a643d11b59206. Both shards independently regenerate that exact schedule from the immutable inputs and reject any mismatch.

The modeled total is approximately 21.5 worker-hours including binary aggregation, before generation, import overhead and real parallel scaling. Half-shard estimates are around 2.7 hours each at four perfectly utilized workers. These are scheduling estimates, not measured corpus timings or proof evidence. The canary, complete shard compilation, ordinary-import join, and legacy import probe were all unexecuted when this packet was first prepared.
