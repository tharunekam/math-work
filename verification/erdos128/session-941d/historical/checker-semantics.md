# Exact leanchecker semantics

Source: https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean

`leanchecker --verbose MODULE` imports the module's dependencies and replays only that module's own declarations with the kernel. It does not recursively replay imported declarations. The original GPath workflow did not invoke leanchecker.

`leanchecker --fresh MODULE` replays the entire imported constant environment into an empty environment and accepts exactly one module. Since GPRealBase imports Mathlib, a final full-fresh replay also includes that dependency closure.

Checking each research module explicitly in dependency order authenticates the complete research DAG against its pinned imported packages; it must be described as module-by-module kernel replay, with normal trust in the pinned Mathlib imports. It is distinct from a measured successful `--fresh` final run.
