# Green14 checked publication handoff

## Current upstream filing on December 5

The original [upstream batch PR #193849](https://github.com/lefttosolve2/open-math-agents/pull/193849) is open. Its nine additions match the original signed Git blobs byte for byte. They include the three reductions in the table below and six direct child proofs (receipts 11177, 11178, 11179, 11180, 11181 and 11186). Continue through this existing PR. Its head is `ac86dce4f670f18b9f4a55f6dbfcc26faba89ad3`. The [73-file dependency audit](https://github.com/tharunekam/math-work/commit/f8c99ea65e009891949867e6d333b93c3d059165) records the nine-file merge preview and each source digest.

The [canonical tree at the time of review](https://github.com/lefttosolve2/open-math-agents/tree/c1440a4e5b08a375d595e89f5d9a70391b4fb175) contained the shared prerequisite. All 73 original destinations were still absent. [Earlier upstream PR #187285](https://github.com/lefttosolve2/open-math-agents/pull/187285) contains four child proofs on the alternative R1 route. Recheck its outcome and the canonical parent before advancing the R2 route. If the nine-file batch lands and the parent still needs the R2 route, check reductions 11233, 11235, 11238, 11243, 11244 and 11248 against their new prerequisites and live priority before filing.

## December 4 checker record

Publisher repair [PR165](https://github.com/tharunekam/math-work/pull/165) merged at `83a413105dcda86051722d2473cac18e20d6e1e9` on December 4, 2026 at 19:07:38 UTC. The actual merge contains exactly the reviewed 15 changed files.

Three first-level children were freshly accepted by the unmodified official checker in [run47403552628](https://github.com/tharunekam/math-work/actions/runs/47403552628), job145288087599. Every invocation exited 0, and every final theorem audit used only `propext`. The canonical checking commit was `73dd523b64377657f4bfec945569d635342cb89c`; Formal Conjectures was `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Lean was 4.33.1.

| Original receipt | Exact registered target | Ready packet |
|---|---|---|
| 11232 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11232/) |
| 11236 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11236/) |
| 11249 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11249/) |

The shared prerequisite is `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.lean`, Git blob `e54a83220f9c5802e87c2fc0f06f801618cce7df`. It landed in canonical commit `93b0799e1349ac590553ead7944d54a4080461fc`. Each checked file is a conditional reduction with four child obligations, whose archived proof tree remains in the 73-file recovery manifest. These checks do not by themselves establish the full Green14 root conjecture.

The [original artifact and its raw contents](official-results/47403552628/) preserve all 40 artifact members and the original ZIP, SHA-256 `69384c94c8d0782e1708556911d67f769ff82428b399d807d4d0ded2926beb7c`. An [independent artifact review](official-review.json) verified all source, prerequisite, verdict, invocation, and ZIP hashes. The raw verdict bytes have not been edited. Sources match their original signed hashes exactly. The [request and checker driver](official-check/) are preserved with their immutable workflow source at `fd77c9ea60b9ce8235f937d2b7acde6bb46a552a`.

## December 4 publisher handoff

Deploy the merged publisher script on the already-authorized macOS host by rerunning its existing `--install` command with all existing arguments and journal preserved. The reviewed script SHA-256 is `0be3984b616b26e5a88d9e2726aa84eca784426c40ae73bf95cd7e96005ef886`. See [the installation handoff](README.md#cli-deployment-and-publication-handoff).

The normal publisher must re-read canonical prerequisites, both registries, all open PRs and live signed receipts, then perform its fresh checker pass and submit each eligible wave. Any observed prior filing wins. Do not erase the original rejected receipts or submit the original 76-file batch again.

At this checkpoint **official_checked is established for these three exact reductions; a new signed submission, host installation, and canonical child merge are not confirmed**. No target lease was taken for these already-sourced checks; registry snapshots at 19:10 UTC had no entries for these three target IDs. The scoped cleanup ownership controls this repair and handoff. Record each new public receipt and canonical matching blob before marking publication complete.
