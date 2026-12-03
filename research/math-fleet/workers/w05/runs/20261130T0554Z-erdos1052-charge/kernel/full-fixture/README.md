# Complete H2 fixture passed the Lean kernel

The complete hierarchical certificate for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2` passed Lean4.33.1 in GitHub Actions run46383663416 at immutable source commit029cea07ef54ee57d186218c9d3fa8e6bcee3062. The run verified all54 stored subtrees plus the root and produced the literal final axiom report for OMA.solution: propext, Classical.choice, Quot.sound.

The complete fixture is434,714bytes, SHA2561d92f33af1725a1bfc51b7e441d97ffcd4fb8e2a08f2c265fb3efc5ab37fd473. Its H2 definition is byte-identical to the registered parent reduction. This establishes the entire finite witness for that copied definition, encompassing20,960 charged rows,7,245 direct entries and978,910 certificate bits. It is one finite catalog branch, not the global Erdős1052 conjecture.

## Observed result

| Check | Exit | Wall seconds | Exact source SHA256 |
|---|---:|---:|---|
| Generic soundness/cache |0|11.785|26e60e886caa9e09fe7886740eec32caf1efc01462fbf016f715323c5e6c4f14|
| Optimized544-row sample |0|50.303|479a61102b345c4be94b7d714090ac59de466221da3d2f1adfbeba39f9e6a465|
| Complete copied-H2 proof |0|1534.389|1d92f33af1725a1bfc51b7e441d97ffcd4fb8e2a08f2c265fb3efc5ab37fd473|

The complete stage had an1800-second watchdog and explicit-j2. Its reported cumulative maximum childRSS was14,612,728KiB on a runner with4 logicalCPUs and16,366,632KiB MemTotal. Lean's kernel decisions within this file are serialized; the measured pass does not validate the earlier hypothetical parallel schedule. The local544-row timing came from a different host and is not a substitute for the observed full-run result.

Independent review authenticated the source identities, reconstructed the raw Lean logs from the GitHub job stream, compared those bytes to the downloaded artifact, and checked all14 named axiom reports across the three stages. The457,386-byte artifact archive has SHA256b73ba5b5774d41d36e74b7f8c9a58834074f3e0c1e0f0e5c71e627f47e7327c0; RESULT.json explicitly records full_fixture_kernel_passed=true and official_checker_attempted=false.

## Remaining publication gates

The actual-import source is433,304bytes with SHA256f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b. Allten exact imported reductions now compile locally. A guarded actual-import diagnostic is running with two explicit Lean threads, and the separate unchanged official-checker pipeline runs at46386261416. Neither has yielded an accepted result in this checkpoint.

The main-based prerequisite integration and final one-file proof PR remain to be completed with fresh eligibility checks, original authorship preserved, independent review, exact-head official evidence and the coordinator's publication-intent fences. No new catalog acceptance or leaderboard credit is claimed for H2 here. The two other finite fleet results at PR62 and PR80 are distinct.

[Full kernel run](https://github.com/tharunekam/open-math-agents/actions/runs/46383663416) · [Actual-import checker pipeline](https://github.com/tharunekam/open-math-agents/actions/runs/46386261416)
