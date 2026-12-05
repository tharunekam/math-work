# Dependency-ordered, 128-row certificate for the W140 Erdős 107 leaf

The original W140 refutation uses 8,339 learned clauses and 193,113 antecedents. Each run of 128 consecutive learned clauses is reordered without moving any clause ahead of its parents. Within a group of eight rows, the ordering favors available clauses sharing previously selected antecedents. This reduces the total number of distinct entries across all eight-row parent tables from 131,357 to 122,711.

The resulting Lean proof contains 66 groups with at most 128 learned rows. Each group proves every value used outside its own local array. The independent audit parses the emitted membership words, reconstructs all selected geometric input clauses, checks all 63,003 references crossing a group boundary, and validates the final refutation with the C checker. The largest group's raw variable coordinates occupy 13,911 bytes.

Run the following from this directory in the worker checkout. Set `W93` to the W93 worker directory at `76b66dfd258c8629c4673b3772450c8239c3bfbd` in `tharunekam/math-work`. Set `OMA` to `lefttosolve2/open-math-agents` at `8330384cd83ca5be080c03e828b5a708eccb2d17`, and `LRAT_CHECK` to the drat-trim C checker identified by the earlier W140 certificate. The parent definition has Git blob `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb`.

```bash
target=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1
python rebuild128.py --w93 "$W93" --parent "$OMA/reductions/${target%.*}.lean" \
  --lrat-check "$LRAT_CHECK" --output "$target.lean" --audit direct.json
```

The complete rebuild starts from the archived compressed seed-18 trace. The conventional reordered LRAT has SHA-256 `d2449ff79332237b226eb032677fb4fff78d83450cbc701bcfbcb9a9bb35d668`. Verification of the emitted Lean source recovers an LRAT with SHA-256 `3a2128caa5718e72466edd6cd541edc47071a3f0a8e86695e8421a14e8d0620e`. The intermediate 520,536-byte Lean file has SHA-256 `d6ccaceb1b6b00b3ed792dee28863ba2392b81ffbe7f399b39236f9d66da461d`. The final 523,184-byte Lean file has SHA-256 `8fc4aca775583640bf84be134e0642955fd630fe38fe60cbb35ef90ae1337f4d`.

All 184,774 binary resolutions in this trace have a single opposing bit. The modulus 587 distinguishes all powers of two on the 577 coordinates. The packed table proposes the corresponding index and the universal W134 soundness lemma proves resolution valid for any proposed index. Direct offsets for all 5,438 selected geometric clauses and a table of 256 membership rotations remove the remaining unary logarithms from the checked computation. The independent audit reads every field from the final source, checks every pivot coordinate and rotation, and obtains the same recovered LRAT. Its W40 geometry and W93 bridge retain their original proof attribution. The generic W134 resolution calculus used in the proof was separately compiled with Lean 4.33.1 at https://github.com/tharunekam/math-work/actions/runs/47502158624.

The official checker uses the canonical target, linter (Git blob `1de1860775096b64aa201a05483e73a5b8309d61`), catalogue (`a9ce8999fa8f93813d0477e74a15f82f63133996`), and checker (`86418813a1ec40ac6f59c89920c7201c5788af1a`). The full-target kernel result is separate from these independent C and syntax checks.
