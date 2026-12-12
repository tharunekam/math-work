# Actual V2 run: constant-only authenticator binding

The independently reviewed template at fix checkpoint `2fe6621e7b6fd6dbe8ce2b4e9bf73e6962829106` is bound only to actual run `48930296156`, job `150490636915` and worker `3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1`. Reversing those three constant substitutions recovers every reviewed template byte. The full normalized AST and all 100 acceptance calls remain unchanged. Workflow ID is 450683867 and attempt 1 is required.

The current worker's driver, request and workflow have complete immutable byte readbacks. The official Formal Conjectures lakefile is a byte-identical reuse of the earlier directly fetched immutable source at commit 9097e2f9. The stock sources and required gates are unchanged. All three stock checks, four strict compiler/kernel pairs, seven ordered axiom reports, three public type examples and six seeded canonical original/copy identity checks must pass. The completed first run's partial acceptance and native failure remain in the separate original archive.

This package is frozen before terminal outcome. It performs no Lean execution and cannot turn an incomplete result into acceptance. `all_990_canonical_leaves_proved=false` and `root_problem_proved=false` remain explicit.
