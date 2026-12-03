# Final independent acceptance review of MO 121687

**The official whole-file checker accepted the exact registered coefficient theorem for every dimension at least three.** At 12:44:17.743782 UTC on 3 December 2026, the run returned exit code 0 for the 512,763-byte v4 proof. The checker's own final axiom audit for `OMA.solution` lists exactly `propext`, `Classical.choice` and `Quot.sound`. The proof depends on neither the registered statement's placeholder nor an additional axiom.

I matched the staged proof byte for byte against the separately frozen release. The checker identified the guarded target as `type_of% @OMA.S_mo_121687.main`, an ordinary proof with the statement prerequisite `statements/mo-121687.lean`. I compared the check script, linter, problem catalog and registered statement with the Git blobs at the recorded canonical revision `44a1159e8f69cbc6cfe55a29d78b653311f39c25`. Each pair was byte-identical. The runtime wrapper and passive monitor also matched their receipt hashes. The successful checker attempt took 883.865 seconds. The total of 1,244.853 seconds includes earlier waits for the runtime.

| Bound evidence | SHA-256 |
|---|---|
| Accepted proof bytes | `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be` |
| Registered statement bytes | `4c08c8ab522b8853726ea140c928a06a012a1dcef055c7c5ae1b18d490e6a63e` |
| Official checker | `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf` |
| Official linter | `177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f` |
| Problem catalog | `3aca811ce338ddba582cd46aef321c3e9fe165220c77207201d3c25a21e9970e` |
| Runtime wrapper | `d3a3f121bb28150c55124a2cfa66e8b97093f1d295ddae61178355b4c8592424` |
| Passive monitor | `c719badc899374315b2b18b58784c08c7eca1c89014d0805df0041945305d544` |
| Official verdict, including axiom audit | `6a7b09b99ee42d321370ec76556dc8a7640e8882effeb1181318042639865a37` |
| Official whole-file run receipt | `89659ce24afea47e3fbcb132f6f42b387bab1e9cb63ca10b7d982356060527cb` |

The accepted log includes stylistic warnings about the numerical proofs declared with `def`. The original source-delta review, which documents their synchronous elaboration, is preserved in `REVIEW-f49fe489.md`. The registered theorem covers all rational polynomial coefficients. The separately reviewed manuscript deduces strict positivity of each partial derivative on the positive orthant from those coefficients.
