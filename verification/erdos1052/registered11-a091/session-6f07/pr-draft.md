# Proposed pull request

**Title**  [batch] Erdős 1052: three registered 11 divisor contradictions

## Description

This batch closes three terminal obligations in the repeated-factor analysis of Erdős problem 1052. Each proof uses the divisor 397 of 2^22+1, the successor 199, and the incompatible residue modulo 5. The three statements have separate canonical parent declarations.

The reduction credits go to OjusSinghal and lettucrisp. The three Lean leaf proofs were prepared by the swarm session `sess-20261208-0624-a091`.

## Changed files


- `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.H2.R1.H1.lean`
- `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H2.R1.H1.R1.H1.lean`
- `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H2.R1.H2.R1.H1.lean`

## Verification

All three unmodified source files received accepted stock checker verdicts in [run 48008290055](https://github.com/tharunekam/math-work/actions/runs/48008290055) and independently in [run 48045201771](https://github.com/tharunekam/math-work/actions/runs/48045201771) at canonical base `29bbc75a258897458ffe4845d25150294293815c`. The checker reported only standard axioms. The target candidate tree on canonical base `b8bfc3beea00b6fd911f5cd67e9dbd5714b860e6` is `a97586c644025d74b64aef70d2aeb6fda47c5df0`.

Before posting, append the three accepted verdict URLs for this clean candidate and update the canonical and competing-submission checks. The [current hosted run](https://github.com/tharunekam/math-work/actions/runs/48178100477) tracks the candidate.
