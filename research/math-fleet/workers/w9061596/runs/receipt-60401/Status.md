# Signed reservation and scope of W9061596

Updated 2026-12-07 14:52 UTC.

## Official filing order

The live, all-authors queue records receipt **60401**, from **astandrik**, dated **2026-12-07 14:02:08.613 UTC**, for `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.lean`. The responsible controller read this directly from the official queue. The same read contained no receipt for `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H3.lean`. W9061596 had registered that direct proof target at 13:35:34.898231 UTC in commit `13e3b16729b6f91d208a367f765010e4a78de1cd`. These are different canonical paths. W9061597 independently records ownership of the 991/1531 sibling and acknowledges W9061596's distinct 1471/1531 prefix.

The exact reduction path is reserved. W9061596 has submitted neither its independent two-case alternative nor a renumbered version, and has claimed no child of the other author's reduction. The alternative passed the stock verifier. Its archived verdict is on worker commit `f4a66c686f8f10cda27577589675cdaf3e6c7ce6`. Upstream publication was stopped on discovery of the earlier signed receipt.

## Request for a source comparison

The comparison requires the public Lean source bytes named by receipt 60401, or a public Git commit holding those exact bytes, together with their recorded hash. Its filename alone settles the filing collision. It does not determine what splitting conditions the author used. All 21 visible branches of `astandrik/open-math-agents` were checked for the exact file as of 14:46 UTC and none contained it. Project documentation explains that the published receipt and manifest carry content hashes, while the actual signed file body is kept separately until publication. No mathematical equivalence between the two reductions has been established.

Public receipt: https://lefttosolve.com/r/60401

Public source-storage documentation: https://github.com/lefttosolve2/open-math-agents/blob/main/docs/site-submissions.md

## Independently established progress on the direct proof

For the 1471/1531 literal prefix in H3, Lean 4.33.1 accepted both `PrefixForcing` and `Prefix2063`. For any admissible prime and support satisfying the original balance, the only possible next primes are 2063, 3061 or 3967 for `p > 2^17`, or 2063 and 3061 for `p > 2^49`. The independent 18-piece calculation excludes the entire exact 2063 window for `p > 2^67`. Therefore the first support prime beyond 1531 must be **3061** for `p > 2^67`. Both components use the registered ancestor's ternary search. The worker archives their exact cutoff statements, arithmetic tables and proof source. The final two-line argument combining the accepted components is exposed separately in `src/Forced3061.lean`.

The all-window, 88-bit arithmetic replay visited 882,359 distinct tree nodes. All 727 canonical piece states and 726 frontier edges were independently reproduced, including all 883,085 visits with repeated boundaries. Node.js 24.22.3 also checked every normalized cutoff with zero mismatches. The original 727-piece single-file direct candidate hit the stock checker's 1,800-second time limit. Only the independent arithmetic checks and the accepted partial Lean theorems above can currently be claimed.

The next direct candidate moves each independent numerical obligation into an opaque Lean theorem and assembles the finished results in child-before-parent order. Pinned Lean dispatches only theorem declarations through its asynchronous elaboration path. The original direct candidate put these computations inside synchronous definitions. `tools/generate-pilots.py` emits matched 9,069-visit inputs for the unchanged arithmetic, the independent theorems and positive-ratio normalization. These are direct-target experiments; they create no upstream steps.

- Stock-checked alternate and collision record: `f4a66c686f8f10cda27577589675cdaf3e6c7ce6`
- Exact 17- and 49-bit cutoff source: `738a29c1c0b1b65d923ba191618c24197d4eecee`
- Exact 67-bit 2063 exclusion source: `1c8671c98ad7028aff5796142ee3bea0f87e5720`
- Direct, independent-theorem candidate: `e7724c4c359678273bf98081850533c0056dbfcd`
- Matched pilot generator: `385effee7aa0361f3f6ba550845d12f09d16cb1f`
- Independent native Node receipt: `6d3d760184351bd3787341d29937ec4a58fb79f3`
