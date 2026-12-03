# Erdős 142 H2 — independently corroborated, already reported

Target: `Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H2.R1.H3.R1.H2`.

The local counterexample takes k = p = 31 and E = (Finset.univ : Finset (ZMod 31)).erase 0. E has 30 elements. Every 31-term progression with nonzero step hits 0 at the residue of -a/d, so E has no such progression. The claimed bound is strictly below 30. This refutes only the registered uniform finite-threshold H2, not the original Erdős problem or its eventual parent.

## Prior work and disposition

The exact target was already reported false on 2026-11-30 in [canonical issue #145420](https://github.com/lefttosolve2/open-math-agents/issues/145420), using k = p = 11 and ten residues. The issue remains open and already includes independent corroboration, including an earlier compiled copied-definition proof. The source reduction originated in [PR #84227](https://github.com/lefttosolve2/open-math-agents/pull/84227). Do not submit a duplicate review or claim a new solution, first formalization, or canonical acceptance. No new report or disproof PR was filed by this run.

## Verification and exact limitations

The final exact-source file is 2061 UTF-8 bytes, SHA256 9a49a955d724e2102fe7ef9783ff3031daa0c9c62e642f1cdf0e958c2b913a76, Git blob 2e030de7ac43632b3c419871abaf5e65636941dc. The unmodified checker pinned to canonical 409d449682945656d92b79ebf3cd7ba8d0e9fa5f rejected it solely because step-disproof submissions are disabled and directs false-step review reports. No flag or validator was changed.

The earlier 2059-byte version passed a focused-import diagnostic against the byte-identical H2 declaration with only propext, Classical.choice and Quot.sound. The final version differs only by the two parentheses required by lint. A fresh focused run of the final version timed out after 120 seconds with exit124 and no log. It supplies no new successful check. Full canonical import-chain compilation was not performed. The accompanying review discloses the reviewer's numerical-helper authorship.

## Coordination

Worker w01 generation18 held target generation1 under run w01-20261203-9b970b7031c0-brave. Canonical source and seven returned open PR heads were checked before the claim, but the initial search missed the earlier issue. Exact public desk requests returned404 without granting a lease. Subsequent all-state review-issue search found the duplicate and research was stopped. The fleet target will be released after this checkpoint. Future target selection must include all-state false-step issues before proof work.
