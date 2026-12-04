# Mixed helper check: twelve declarations accepted, cap file failed

Run: https://github.com/tharunekam/math-work/actions/runs/47282852178
Evidence commit: `05905371429017b4647c981c8e70a164aa42532b`.

MaskComplement.lean (4 declarations) and VegaStructure.lean (8 declarations) each exited zero and passed their independent nonce-bound axiom reports. Their complete command/stream receipts are archived here. In particular, the exact graph has an independent set of weight at least 21/62 under any normalized real weighting. Each accepted declaration depends only on propext, Classical.choice, Quot.sound.

VegaCap.lean exited 1. The failure is not accepted and does not invalidate the separately checked files. The failures concern pivot-variable substitution and incomplete simplification of finite Sum/Fin terms and closed finite-set facts. The raw failure output is retained for diagnosis.

The aggregate run failed. The claimed target remains unverified with one sorry; no official OMA acceptance or upstream readiness is asserted.
