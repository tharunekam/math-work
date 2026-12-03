# A275656: independent immutable source/request binding

**Verdict: PASS.** The prepared request binds the exact proof already reviewed to the controller-authenticated source commit S. No material mismatch was found. This local check does not establish hosted Lean success or repository acceptance.

| Role | Exact identity |
| --- | --- |
| Proof source S | `664e9ad7eb46288a9344fe949067646072351a60` |
| Proof base | `0359fcdc807047ee0eda3b5c83418506e3ac8874` |
| Statement/reduction source pin | `0359fcdc807047ee0eda3b5c83418506e3ac8874` |
| Source branch | `research/math-fleet/w08-a275656-candidate-20261130T1151Z` |
| Canonical proof path | `proofs/oeis-a275656.R1.H1.lean` |
| Proof SHA-256 | `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0` |
| Proof Git blob | `32e868cd2bc45ad7e32ad61b4cd17186292ef291` |
| Proof length | 10751 bytes |

The separate source identity records the controller's authenticated source/branch readback and one-added-file diff. Its SHA-256 is `592fd7e9668ebde514c832bfb1dc750be557f82ed6b18c91747083953c3c9f4e`. I recomputed the local proof's length, SHA-256 and Git blob and checked them against that record and the completed mathematical review, SHA-256 `439b9de2df7e7728dcde746ca2254bb03f78ecfbbc773788f697e31b44b057c2`. This binding adds the subsequently assigned S without altering the original review.

## Request and verification key

| Item | Independently recomputed value |
| --- | --- |
| Request bytes | 873 |
| Request SHA-256 | `a0ad36860635f0f85f4b84a4c8618da227f9e5b81a9309f43bc3bf61bf952822` |
| Request Git blob | `496f92140811c90140300615fe5892a737e475a6` |
| Verification key | `09cfc186410d21628df549f473db0bc14b141b504640587507a517b925b83b5f` |

The exact field set matches the previously reviewed request schema. The target, canonical path, source S, proof hash/blob and `w08-a275656-finite-<S>` label match the intended source. Both source and checker repository remain `tharunekam/open-math-agents`. Every nonidentity field, including all six checker/dependency/runtime pins, is unchanged from the reviewed A267861 request. There are no additional request flags.

The verification key was recomputed from canonical sorted compact JSON of those six pin fields plus `proof_path` and `proof_sha256`, following the frozen original definition. It deliberately excludes S and the request label; the full request and source identity provide that binding. All values agree with the supplied successful original-validator record, SHA-256 `7681cf91a32b8a91dd073b1d495fe703dba695bbb4986fa9503d028ad6b98d92`. The original verifier itself retains SHA-256 `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c`.

## Reviewed driver and unchanged workflow

The selected driver is exactly the independently reviewed A275656 variant, SHA-256 `ce59299ecead9722250b36a955d206bb147f9c8470ec1223471cf95b693a40c4`, Git blob `58fdc69cd35c14606245d6f29a8c846a4f1233ee`. Its selected reduction is `reductions/oeis-a275656.R1.lean`, Git blob `09b71544e25514078575e140b5f17aac66acd2fd`, matching the admitted source. The adapter review has SHA-256 `ae1b8d68465608571fdab110a385381967cea5b9a2cc994509bb73257ede551c`.

The workflow remains byte-identical, SHA-256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`.

## Scope

Workflow/request commit W is unassigned in these inputs and must remain separate from S when genuine actual-run evidence is recorded. No W, run, job, artifact, kernel acceptance, PR acceptance or merge is asserted here. No remote call, runtime execution or frozen-source/request edit occurred. The finite H1 scope and @dogaozden credit remain unchanged; H2 and the parent conjecture are separate obligations.
