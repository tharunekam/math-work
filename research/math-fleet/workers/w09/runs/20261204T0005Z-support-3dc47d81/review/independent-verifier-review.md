# Independent review of the MO 503885 verifier

The verifier checks the existing proof in [upstream PR 179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) against the official checker pinned on December 4, 2026. I verified the workflow source, proof, registered statement and checker interfaces before dispatch. A fresh kernel verdict requires a completed run.

| Independently checked item | Result |
| --- | --- |
| Reviewed workflow | SHA-256 `471a02c6f5ef94bfd40331513ceb266b78714cbf325baa75181ed8a1a97a69cd`. Git blob `d99979c740a74e1173821848f3b3406071b4584f`. YAML parsed and all three Bash scripts passed `bash -n`. |
| PR head and archive | PR head `f403620bf1a20a99985b45b44eb518d46e63532a`. The archived standalone proof at `tharunekam/math-work@c7b53a39daaaae582688886e2e7a648d934554e0` has the same Git blob as the upstream file listing. |
| Standalone proof | 35,343 bytes and 862 lines. SHA-256 `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`. Git blob `6182ecee0a8841732843a756b59befad1ba12d0e`. |
| Registered statement | SHA-256 `42e50a7805d39863521f52d1b8581adfc6701ad1caa3d1488275ba639553c0ff`. Git blob `766d846a1bee1d8243bebf7234a2685affe18723`. |
| Canonical checkout | `lefttosolve2/open-math-agents@45583739b5a48476aafa12295eb4ffdca4394523`. Workflow verifies the `tools` tree `bd31ae738464861deea081256c62177c3d90223c` and `data` tree `aec07a153dc3cad64bddac60b64af57a3fb79aff`. |
| Official checker | Independently hashed `tools/check.sh`. Git blob `86418813a1ec40ac6f59c89920c7201c5788af1a`. SHA-256 `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf`. |
| Official linter | Independently hashed `tools/lint.py`. Git blob `1de1860775096b64aa201a05483e73a5b8309d61`. SHA-256 `177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f`. |
| Lean release | The official `leanprover/lean4` release metadata for v4.33.1 reports archive SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. The workflow verifies it before extraction. |

The statement quantifies over every finite group and every nonnegative real-valued measure of mass one. It includes the endpoint where the convolution defect equals 1/10 and requires a subgroup whose uniform measure is within five times that defect in the sum norm. The proof's only import is `OMAStatements.S_mo_503885` at line 1. Line 844 declares `theorem OMA.solution : type_of% @OMA.S_mo_503885.main`. A source scan found no `sorry`, `admit`, axiom declaration, unsafe declaration, `native_decide`, `set_option` or custom elaboration command in the proof.

The workflow calls the unmodified `bash tools/check.sh` on these bytes. I read the pinned checker. It restates the expected theorem type with root-qualified names, compiles the submission and audits the theorem's transitive axioms. The accepted branch allows only `propext`, `Classical.choice` and `Quot.sound`. The workflow verifies the Formal Conjectures HEAD against the catalog, hashes its manifest, checks its Mathlib revision and verifies all resolved package revisions.

The success gate requires a zero checker exit, accepted verdict, exact target and declaration, proof polarity, expected file and prerequisite, and the checker's kernel-acceptance reason. The run log includes lossless base64 of the raw verdict and SHA-256 of both verdict and check log before that gate. The artifact preserves the proof, statement, source identities, raw verdict, exit status and check log.

The push trigger is confined to one workflow path on the isolated support branch in `tharunekam/math-work`. Contents permission is read-only. All three checkouts disable credential persistence. No repository secrets are referenced. Both action pins resolve to commits in the official action repositories. The workflow has no step that modifies the upstream PR or fleet assignment.
