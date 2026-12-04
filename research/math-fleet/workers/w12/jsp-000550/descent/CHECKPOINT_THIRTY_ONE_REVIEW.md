# Checkpoint 31: proper-power product equations

Parent checkpoint: 98c204892182c0082d43c6594f48ed2ae5917001. Arithmetic/source commit: d7b56f26a668680d9e9fcda9e87914f1ac7fef6d.

A direct all-height polynomial approximation argument establishes a finite exact earlier-center bound for any ratio (u/v)^e with e>1 dividing the length. See ../proper-power/README.md. This does not require a specialized Mordell-Weil upper bound. For 3<=k<=30 the independent rational audit checks all 54 admissible cases and their caps. Twelve terminal ranges were exhausted by two independent algorithms, with 6,851,308 earlier starts checked in the unpruned C++ pass. Three product equalities remain, all overlapping. No disjoint equality occurs in these twelve cases.

The execution cutoff of 100,000,000 for the terminal cap leaves 42 finite ranges open. The cutoff is not a hypothesis of the global bound or of the twelve classifications. No other lengths or primitive coefficients have been classified by this argument. Next: tackle remaining bounded cases using larger exact congruence wheels and monotone checks; independently continue the primitive-length-seven global argument (not previously replayed local elliptic tests). Preserve the full original claim #59. No complete proof, counterexample, prize filing, acceptance, or new Lean kernel receipt.

Actual checks: producer exit success, independent C++ exact stream enumeration exit success, verify.py exit success; exact output in ../proper-power/verify.log. These are separate implementations by the same worker, not a second reviewer. Full result.json is reproducible from committed code; its digest and source/log digests are recorded below. Prior C30 proofs and kernel receipts are unchanged.

SHA256:
```
c4a77c9f35ae986c6d318d8fde5a5a4b9abb14623b06bbb4602951a7756d852d  check.py
abf59a70eff35716110e62b09fc2ae1a1dfe671a737761f92facebc848787832  complete.py
735c96c82474ebfa10a09105b4ca7520d35f7b8ef8645edf6ad75cee93f97661  independent.cpp
77f057430468260f03a198bdd481b1abc96c4b1a0088a6b4bad3e8387e151e27  verify.py
20b9c4eae272f00332ac1b17b6344c2d24a4ccea43675eb980b2daca47964850  run.log
ec32459b9a94d5c5e5dd92e676efcd3abc7a8c895b4a4c9903c8604822ae9986  independent.log
322a2446ab17dcbc3479fbb692c689f338d4903ee2b8688809b6567c26e13b46  terminal-input.txt
f4b4c76cd34f80a4aa18e19e7a02ec5f75077f6dbbe1d6548d907a895fa92748  verify.log
9be78c59c4e4e1ec499922a0e231d5fae11ee942f4f3c7f83c2202d3f24fe924  result.json
```
