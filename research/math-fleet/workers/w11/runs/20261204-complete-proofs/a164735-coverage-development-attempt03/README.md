# Kaprekar coverage adapter development — attempt 03

This runs only the repaired ThresholdAdapter, ConditionalNoNineAdapter, and ConditionalClassifyAdapter with180-second per-file caps. The successful KnownFamily helper is unchanged. The two original arithmetic checks continue in run47249595661; they are not duplicated here.

Every input, runtime revision, compiler, driver, and receipt-core hash is pinned. The driver and receipt core are unchanged from attempt02. Both conditional adapters retain explicit arithmetic hypotheses, so compiling them does not establish the exclusion, registered H1 target, or root. Every result retains official_checked=false and coverage_complete=false.

The original compiler failures and exact rejected sources are archived separately under runs/20261204-a164735-development-results/attempt-02. No checker, statement, or canonical dependency is modified.
