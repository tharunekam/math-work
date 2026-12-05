# Classifier soundness and modular-exponentiation kernel comparison

The pinned Lean 4.33.1 checker accepted the isolated composite-number classifier and the radix-independent modular exponentiation identity. It also verified 560 modular residues for each implementation, covering both bases 2 and 3 at 280 moduli from the 47 subtree.

| Development module | Compile time (s) | Axioms reported |
| --- | ---: | --- |
| ClassifierIsolated | 6.748 | propext, Classical.choice, Quot.sound |
| PowerRadix | 5.809 | propext, Classical.choice, Quot.sound |
| Radix16Bench | 8.400 | propext |
| Radix256Bench | 8.319 | propext |

Each module compiled with `lake env lean -DwarningAsError=true -o …` at status 0. The durations include Lean startup and imports. The observed 0.081-second difference provides no basis for changing the existing radix 256 in the full certificate. The mixed cut and complete registered proposition have separate checks.

- [Workflow run 47496314333](https://github.com/tharunekam/math-work/actions/runs/47496314333)
- Original ZIP artifact 15924570005, SHA-256 `aad23f56f7c06d496db16fa8b4307975137e80b79d5d26031a643755ea8bafd8`.
- Worker request `97d4cce19d97e32298b6bef98a773621bb34a56e`; Lean compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
