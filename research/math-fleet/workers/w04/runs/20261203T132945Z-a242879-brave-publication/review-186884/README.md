# Independent per-file review of PR 186884

AlexZander-666 authored the proof in `proofs/oeis-a242879.R1.H1.lean` and submitted it in [upstream PR #186884](https://github.com/lefttosolve2/open-math-agents/pull/186884). The submitted source is archived byte for byte. The review covers that single file in the seven-file PR.

The independent local run used the stock checker at head `f82de0cdeadff3745ab750c400192dcad3193eb4`. It accepted `OMA.solution` at the required type `OMA.R_oeis_a242879_R1.H1`. Lean, the stock checker, and the recording wrapper exited 0 in 297.826 seconds. Lean reported the axioms `propext`, `Classical.choice`, and `Quot.sound`. The pre- and post-run manifests bind 105 files to the same detached head.

## Evidence

- [Original proof](exact/checkout/proofs/oeis-a242879.R1.H1.lean) and [raw foreign commit](exact/commit.raw).
- [Stock per-file verdict](exact/checkout/foreign-check-v1-verdict.json), [run metadata](exact/checkout/foreign-check-v1-run.json), and [independent review of terminal evidence](exact/terminal-review.json).
- [Inputs before checking](exact/checkout/foreign-check-v1-inputs-before.json) and [inputs after checking](exact/checkout/foreign-check-v1-inputs-after.json). Every stock tool and data file is identified by its Git blob and SHA-256 in these manifests. Targeted source, checker and reduction are also included.
- [Pinned local runtime](exact/runtime.json), [execution preparation](exact/README.md), and [timing extracted from the run receipt](timing.json).
- [GitHub state sampled after checking](pr-and-main.json), [separate mathematical source replay](source-audit.json), and [original upstream source at the checked commit](https://github.com/lefttosolve2/open-math-agents/blob/f82de0cdeadff3745ab750c400192dcad3193eb4/proofs/oeis-a242879.R1.H1.lean).

The recorded launcher references the original checkout and worker runtime. A reproduction needs the complete 105-file inputs and the referenced pinned runtime. The raw verdict and terminal receipt can be inspected directly in this archive.
