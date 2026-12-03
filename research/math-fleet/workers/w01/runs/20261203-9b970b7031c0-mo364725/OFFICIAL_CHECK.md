# Officially checked MO364725 reduction

The official unmodified checker accepted `reductions/mo-364725.R1.lean` at source commit `af8f23392d28280c625465050373be70e4cbac1b`. The original problem remains open: the reduction leaves H1 and H2 as higher-dimensional completion obligations. It completely proves dimensions 1 and 2 and proves edge completion in every dimension.

- Checked source SHA-256: `b35548f0c8207da0ea1f1625ac87b0a3c8f33412adbfb8f28dc803c7e04ffbf8`.
- Original raw verdict SHA-256: `9a688152a13847bd28a4139f6ff3a7688c98a581ca427caff51c091c57e317e7`.
- [Successful official checker job](https://github.com/tharunekam/math-work/actions/runs/47161809962/job/144451077469), completed 2026-12-03T17:26:03Z, exit 0.
- Canonical checker revision `320eb021429b19fdfd4981837f42f4a129baea0b`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1.
- Exactly the permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Original Actions artifact 15752559209 was downloaded and its 2094-byte ZIP hash matched the upload log. All nine original text files are preserved under `publisher-intake/actual-results/`. The raw verdict is byte-identical to the job log JSON line.

The supported reduction intake is `verification/oma-publication/ready.json` on math-work main. The three-file proposal adds the original source, original receipt and one manifest row. The unchanged publisher validator accepted this archive shape; no publisher rules or ownership guards were changed. The 30 previous manifest rows remain unchanged. This is prepared intake, not an upstream acceptance or merge. The single coordinated publisher retains final publication responsibility.
