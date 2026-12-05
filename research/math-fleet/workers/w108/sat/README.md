# Reproduce the accepted W108 proof

This directory reconstructs the 399,199-byte Lean proof of the `g 5 6 8 = false` leaf of Erdős 107. Its SHA-256 is `a36cfa27b1ebd7eca63416da397ec80228b133f15637bba472d4d41c9fee4930`. The official checker accepted this exact file under Lean 4.33.1 and reported `propext`, `Classical.choice` and `Quot.sound`. [Worker proof commit](https://github.com/tharunekam/math-work/commit/383a3bc557a906fd52bf84da5f685925411e0e41) · [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47488586422)

The reduction by @paulogeyer fixes seven signs on 16 ordered points and concludes that oppositely colored chains of sizes (4,4) or (5,3) share their endpoints. The encoding numbers each increasing triple `(a,b,c)` by `1 + C(c,3) + C(b,2) + a`, giving 560 Boolean variables. Packet constraints exclude alternation on three of a quartet's four triple signs. The other clauses encode the seven anchors and exclude all-true five-point chains, all-false six-point chains, and both joined configurations. The Lean bridge derives all four exclusions from the hypotheses and the negation of the conclusion. Unit propagation then derives the empty clause.

## Reconstruct from the archived certificate

Run these commands from this directory with Python 3. The documented clean replay used CPython 3.12.16 with its standard library. This reconstruction runs offline and does not invoke a SAT solver.

```sh
set -eu
work_dir=$(mktemp -d)
proof_name=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H1.lean
python3 generate_proof.py --output "$work_dir/$proof_name"
python3 verify_payload.py r2-s0 "$work_dir/$proof_name"
cmp "$work_dir/$proof_name" "../proofs/$proof_name"
```

`r2-s0/original_core.jsonl` records 3,451 geometric clauses by identifier, rule, ordered points and literals. `r2-s0/trim.lrat` stores 3,600 derived clauses and 59,220 positive unit-propagation hints. `checker.lean.in` contains the generic soundness proof for the replay. `generate_proof.py` packs the two input files into three radix-8 tables and emits 113 kernel-checked batches. The table definitions use the scoped recursion-depth settings and noncomputable section from the accepted source. `verify_payload.py` independently decodes the tables from the generated Lean file and replays the derivation to the empty clause.

The generator reads the unmodified sibling proof in `vendor/`, created by @bajisci in upstream PR #177692. The W108 proof uses its geometric chain and bit-index lemmas. Before extracting referenced lines, the generator checks the upstream Git blob ID `3f0f3134f0b5d8bfdc6ad5ebfc51c77e001cfd15`. `--template PATH` accepts another exact copy. The upstream license and notice accompany the snapshot. [Credited immutable sibling source](https://github.com/lefttosolve2/open-math-agents/blob/7aef0e461ec16b0d73796db8759a35dec73cdb99/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H4.lean)

## Regenerate the certificate from all geometric clauses

Use the `cadical` executable from the Lean 4.33.1 Linux x86-64 distribution, version `2.1.2`. `CADICAL` may name an executable on `PATH` or give its full path. Run after the first block to reuse `work_dir` and `proof_name`.

```sh
cadical_bin=${CADICAL:-cadical}
"$cadical_bin" --version
python3 finite_case.py "$work_dir/base"
solver_status=0
"$cadical_bin" --no-binary --lrat "$work_dir/base/input.cnf" "$work_dir/base/proof.lrat" > "$work_dir/base/solver.log" || solver_status=$?
test "$solver_status" -eq 20
python3 trim_lrat.py "$work_dir/base"
python3 refine_core.py "$work_dir/base" "$work_dir/rounds" --cadical "$cadical_bin"
compact="$work_dir/rounds/r2-s0"
cmp "$compact/original_core.jsonl" r2-s0/original_core.jsonl
cmp "$compact/trim.lrat" r2-s0/trim.lrat
python3 generate_proof.py "$compact" --output "$work_dir/solved-again.lean"
python3 verify_payload.py "$compact" "$work_dir/solved-again.lean"
cmp "$work_dir/solved-again.lean" "../proofs/$proof_name"
```

The initial solve uses 146,335 clauses and exits with status 20 (unsatisfiable). The first trim retains 4,060 derived clauses. Each of three refinement rounds tries seeds 0, 1 and 17 on the preceding retained core. The recorded run selected seed 0 in each round. `digests.json` records the byte counts and SHA-256 digests for all six compiler-independent files of the final `r2-s0` solve, the credited template, the generator inputs and the exact accepted Lean source. A clean run reproduced all six compact digests and matched the accepted proof byte-for-byte.
