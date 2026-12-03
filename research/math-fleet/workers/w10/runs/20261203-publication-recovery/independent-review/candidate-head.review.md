# Clean candidate content binding

PASS for commit `0d745c75195f25ffb7575c302a19afb3e843337c`. The candidate adds exactly the five reviewed Lean source blobs to canonical base `c3308c34b32c8c0925d5e6f1b8940b8ce2cf6886`. It preserves all 15 consumed checker/policy/canonical dependency blobs, the nine pinned runtime package revisions and compiler recorded by both successful original runs. All eight consumed reduction module names map uniquely to the expected source paths in the actual candidate tree. Each source is byte-identical to both original hosted input artifacts and remains below 524288 bytes.

The actual leaf workflow ran at research commit `f242bdbdac3723b5d9cca11cf1ecc5bda5da9b85` in run 47052755983; the four prerequisite checks ran at `7d9687710492182245fa5e178cdd59bc0a549fe9` in run 47055388015. The official checker revision actually run was `5c70424381b568311d4737d36992f205aa83d756`. Those original receipts remain unchanged. No workflow execution at the clean candidate head is claimed.

## Coordinator evidence mapping

The original coordinator requires `official_local.head_sha == artifact.head_sha` and exact proof hash/target, accepted official report, checker revision, and independent review. Its CLI contract calls this the candidate head. The operating protocol checks first and then stages the clean upstream-based submission branch. A separate explicit content-equivalence certificate can therefore bind authentic official acceptance of the exact checked input closure to the clean candidate artifact. Use the actual clean commit for both head fields, keep the real checker revision and CI trigger heads, and point `report_ref` to the head-bound certificate linking the unchanged original receipts. Do not relabel the original verdict or claim a CI run happened at the clean commit.

None for this actual candidate commit.

A new official check is needed if source bytes, consumed checker/policy/runtime/ancestor inputs, import resolution or checker options change, or if equivalence cannot be demonstrated. Commit packaging alone does not require another Lean execution. Upstream successful CI and merge are separate later gates tied to the submitted head.

Review JSON SHA256: `5bda5449e27ec5ca2bd9c31d34ec0799828f32fac0e2437d6b5d86153fc6438a`.
