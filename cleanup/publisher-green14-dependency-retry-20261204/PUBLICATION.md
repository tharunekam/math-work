# Green14 checked publication handoff

Publisher repair [PR165](https://github.com/tharunekam/math-work/pull/165) merged at `83a413105dcda86051722d2473cac18e20d6e1e9` on December 4, 2026 at 19:07:38 UTC. The actual merge contains exactly the reviewed 15 changed files.

Three first-level children were freshly accepted by the unmodified official checker in [run47403552628](https://github.com/tharunekam/math-work/actions/runs/47403552628), job145288087599. Every invocation exited 0, and every final theorem audit used only `propext`. The canonical checking commit was `73dd523b64377657f4bfec945569d635342cb89c`; Formal Conjectures was `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Lean was 4.33.1.

| Original receipt | Exact registered target | Ready packet |
|---|---|---|
| 11232 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11232/) |
| 11236 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11236/) |
| 11249 | `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4` | [Source, prerequisite, raw verdict and publisher marker](checked-handoffs/11249/) |

The shared prerequisite is `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.lean`, Git blob `e54a83220f9c5802e87c2fc0f06f801618cce7df`. It landed in canonical commit `93b0799e1349ac590553ead7944d54a4080461fc`. Each checked file is a conditional reduction with four child obligations, whose archived proof tree remains in the 73-file recovery manifest. These checks do not by themselves establish the full Green14 root conjecture.

The [original artifact and its raw contents](official-results/47403552628/) preserve all 40 artifact members and the original ZIP, SHA-256 `69384c94c8d0782e1708556911d67f769ff82428b399d807d4d0ded2926beb7c`. An [independent artifact review](official-review.json) verified all source, prerequisite, verdict, invocation, and ZIP hashes. The raw verdict bytes have not been edited. Sources match their original signed hashes exactly. The [request and checker driver](official-check/) are preserved with their immutable workflow source at `fd77c9ea60b9ce8235f937d2b7acde6bb46a552a`.

## Next publisher action

Deploy the merged publisher script on the already-authorized macOS host by rerunning its existing `--install` command with all existing arguments and journal preserved. The reviewed script SHA-256 is `0be3984b616b26e5a88d9e2726aa84eca784426c40ae73bf95cd7e96005ef886`. See [the installation handoff](README.md#cli-deployment-and-publication-handoff).

The normal publisher must re-read canonical prerequisites, both registries, all open PRs and live signed receipts, then perform its fresh checker pass and submit each eligible wave. Any observed prior filing wins. Do not erase the original rejected receipts or submit the original 76-file batch again.

At this checkpoint **official_checked is established for these three exact reductions; a new signed submission, host installation, and canonical child merge are not confirmed**. No target lease was taken for these already-sourced checks; registry snapshots at 19:10 UTC had no entries for these three target IDs. The scoped cleanup ownership controls this repair and handoff. Record each new public receipt and canonical matching blob before marking publication complete.
