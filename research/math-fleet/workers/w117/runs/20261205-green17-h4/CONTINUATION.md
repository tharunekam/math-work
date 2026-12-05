# Green17 H4 continuation

W117 continues directly from W02 commit `45189b33ef86e3cff307f2d750d328e6d536655b`. Its numerical branch claim is `47515936a6c10bdee5b838c28d71d503be90af54`; the canonical registry granted generation 1 at `cc6af847009b5cdcb7edd6cdde433e0193cdfd9d`.

The official original problem asks for the finite H4 coloring implication. W02 established a Lean bridge from unsatisfiability of its 278-variable formula to the target. The original formula comprises 21,602 clauses and has SHA-256 `0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729`. Its frozen outer-276 cover still contained 352 unverified obligations and two open regions. A distinct resumable search had 53 pending cubes.

The primary worker is constructing certificates for unresolved frozen cubes using only the original constraints. The residual module states exactly how verifying each restricted formula and proving that the cubes cover all models would imply unsatisfiability. Each locked subtask has a distinct scope. The analytic effort handles color structure; the module-replay effort resumes the eight-red certificate after chunk 005. Any intermediate theorem or checked certificate is recorded at its proven scope. The original upstream H4 checker is pending.
