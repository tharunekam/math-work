# Verified integrated High checker

`SevenHighStrong.sharpSound` compiles with exact Lean4.33.1 and recursively depends only on propext, Classical.choice, and Quot.sound. Its checked source SHA-256 is `b6e68f1363744e0bee5552e0f61d6605419520468c75d42cf67dde2d169b98ae`. The full command, stdout, exit status, dependency pins, timings, and memory measurement are in the compile receipt.

The theorem combines the residue-two-mod-three path potential, the proved fourfold Mersenne gap/tail, and the strict reserved three-budget. The large seed cannot be a pure three-bottom; hence no extra multiplicative seed factor remains. This recursive audit also covers the potential and reserved-budget lemmas used by the proof.

The check imported the previously verified baseline SevenHigh object. Its exact source/receipt are preserved under `proof_composition/sharp/baseline_sources/`. The local base-source data split is a separate pending rebuild and is not silently counted as verified by this receipt.

An earlier execution session disappeared without a receipt; that is recorded as an unknown result. The first completed attempt found mechanical rewrite/cast issues and failed. Those issues were fixed, and the successful retry is preserved alongside the failed attempt and durable logs.

This is certificate soundness, not a complete certificate for the catalog target. Fixed-case soundness, exact initial configurations, full certificates, and the official exact-target check remain necessary.
