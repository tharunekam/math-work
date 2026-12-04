# Clean research-helper verification — run47418382010

Status:SUCCESS. This is a helper receipt; the exact Erdos661.erdos_661 root remains unresolved with one explicit pending hole and is not submission-eligible.

Source commit:41dafa2e0ace1293a8d4ccbea763099b9066d859
Source SHA256:f6c5bcd50ce956a189ac8aac79d5368502dd760cb9f4a202c669429c8cd86be7
Declarations:106. Compiler exit:0. Research checker exit:0. Warnings:0. stderr:0bytes.

Lean:Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Formal Conjectures:9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib:0df444a360eaa60ab8c11dca51a86af692955474
Allowed axioms:propext,Classical.choice,Quot.sound only.

Exact command:
```sh
lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean
```

Dependency build command:
```sh
lake -v build FormalConjectures/ErdosProblems/661.lean
```

Workflow:https://github.com/tharunekam/math-work/actions/runs/47418382010
Job:145340063150.

The archive contains the complete compiler messages, exact command, toolchain identification, source and audit hashes, exit codes, empty stderr, dependency build output, and unabridged timestamped job log. The canonical nonarithmetic Gram-cloud lower bound is among the newly accepted26 declarations. This receipt does not claim the complete universal modular theorem has been Lean-proved.
