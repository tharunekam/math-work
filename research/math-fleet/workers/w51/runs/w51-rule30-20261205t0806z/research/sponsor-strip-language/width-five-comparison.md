# Comparison with the published five-cell language

Katip Kurtuluş and collaborators introduced the arbitrary-width long-run-tail principle in sponsor PR 437. Sponsor PR 456 gives the 35-productive-state width-five observer, proves its minimality, and bounds its length-n language by 1545(55/38)^n. The original Lean source is Rule30LongRunTails at Git blob 1355aa942d85e62d212a9aed2bad4cf1b28b5d54.

At width six, the product of the two deterministic observers has 437 reachable pairs, including 316 pairs in which both observers accept. Every continuation accepted at width five is accepted at width six. A shortest strict witness is `0000000000100` (ten whites, one black, two whites). The witness proves strictness of these two particular languages. It does not establish priority for excluding this individual periodic word by other methods.

The new proof candidate imports the original five-cell language and its equivalence theorem. It verifies the 316-pair forward simulation and checks the witness. The growth lower bound 3/2 for the six-cell observer exceeds the established width-five upper rate 55/38. The unrestricted singleton conjecture remains open.

Sources: https://github.com/WolframInstitute/Rule30PrizeKit/pull/437 and https://github.com/WolframInstitute/Rule30PrizeKit/pull/456.
