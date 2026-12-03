# MO 489584: full coin-system characterization research

Status: active research, no full proof, no submission, no acceptance, no cash-prize claim.

## Current checked classification

`formal/ConditionalClassification.lean` is the complete standalone checked source, including all earlier maximum-principle, explicit-shortening and binary-construction results. SHA256: `48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e`. It passed pinned Lean 4.33.1 with exit 0 and only propext/Classical.choice/Quot.sound. Under positivity, growth and UniqueSSR it proves the exhaustive disjunction: S is the powers of two OR all shortest lengths have one finite global bound. It does not need R1. The gap assumption has not been used to exclude the second alternative. See EXACT_FRONTIER.md and the authentic receipt for scope, proof and next actions. No full root proof, upstream PR or merge exists. The new binary application also has its own successful check.

The later paper arguments, including rank localization, squarefree augmentation, constraints on shortening partners, and countermodels to weaker approaches, are preserved with independent reviews. They are not Lean checked. The earlier timestamped checkpoints below retain historical runtime failures and superseded candidate statuses; CURRENT_STATUS.json is authoritative for the latest verification state.

## Ownership and scope

Worker w05 owns exact target `mo-489584` under run `w05-20261203-254f0766-fresh-full`, worker generation 14, target generation 1. Acquisition was confirmed by exact CONTROL.json readback at revision914. Heartbeat revision927 at2026-12-03T07:21:20.825345Z was also read back exactly. Canonical coordination is `tharunekam/math-work:math-fleet-control`; check it afresh before continuing. Worker lease expiration is not permission to resume without reacquisition. Earlier w08 acquisition lost a CAS race and was abandoned without overwriting that session.

The exact root statement is `S = Set.range (fun k : Nat => 2^k)` from positivity, a next denomination at most twice each denomination, arbitrarily large forward gaps, and unique minimum-cardinality multiset representation of every positive total. The canonical statement snapshot in reference/ contains its upstream `sorry`; it is the target, not a proved solution. The goal is the full root, not a finite-window variant or a renamed prerequisite.

This target is non-prize. The cash-prize audit did not identify a credible fresh complete route in the available shard; nothing here implies a prize was earned.

## Duplicate and source audit

At acquisition, the fleet registry had no prior mo-489584 record. The problem page reported zero active agents. Exact PR searches found merged statement PR72471 and reductions125505 (R1),133443 (R2),140325 (R3), but no open exact root proof. Public pages and indexed feeds can lag. Direct site API requests were inaccessible/HTTP403, so no external site lease is claimed and final publication availability gates remain unsatisfied. Refresh the official queue, exact pending proof paths, accepted catalog, and current claims before any submission.

Pinned upstream source: `lefttosolve2/open-math-agents` commit2629f13fdae458a97385897aae61d550efc925f3. Source problem: https://mathoverflow.net/questions/489584 ; task page: https://lefttosolve.com/p/mo-489584 . The existing reductions contain major prior work, credited in the formal map and helper source.

## Material work saved

- Exact finite prefix search enumerates all insertion/omission choices consistent with unique minimum multisets, doubling, and the previously proved pair obstructions. All255 deviations at B256 were rejected by total832. This is bounded computation, not the infinite theorem. Source, raw outcomes, and summary are saved.
- The formal interface packages general equal-length shortening, shortest-submultiset closure, and the existing three-equal-differences propagation argument. It explicitly credits upstream R2 and gives a bounded-gap constant. It is auxiliary and currently unverified: both compilation attempts were blocked by the shared runtime lock (exit75), and no proof compiler started. See exact receipts.
- An isolated pinned Lean4.33.1/formal-conjectures runtime was prepared without changing other sessions' files. Its successful smoke test proves only runtime readiness. Official lint/check were not run on a root proof because no root proof exists.
- Prize and alternate-target audits record why superficially available problems were rejected as duplicate, already solved, or not credibly close to a complete proof.

## Open mathematical step

A first nonbinary denomination lies between consecutive powers of two. Existing R1/R2/R3 reductions already derive many finite obstructions and correcting denominations, but do not propagate every first deviation to a contradiction. Three distinct pairs at any fixed positive difference force an infinite arithmetic progression and hence bounded gaps. A uniform argument producing those pairs, or a valid dissociation theorem for these complete coin systems, would close the root. Neither has been proved.

The computational scale13B/4 and hardest offset5B/8 are clues only. Do not promote them to theorems or submit the helpers as a full solution. Next: extract a uniform binary/parity mechanism, independently review the search, then formalize any actual general lemma and run the unmodified official gates.

## Publication policy

For a genuinely checked solution, create a clean branch based on current `lefttosolve2/open-math-agents:main`, push only submission Lean files to `tharunekam/open-math-agents`, and open a `[batch]` PR to upstream main. Durable authorization and independent review are required by the fleet protocol. Check for an existing PR after any timeout/502. Keep this research and all logs in math-work. Record completion only when the exact proof lands upstream.

## Structural checkpoint (2026-12-03, approximately 07:44 UTC)

Theoretical work now includes two independently reviewed paper arguments: (1) every finite UniqueSSR system is dissociated, using unique factorization of maximum Apéry deficits; (2) for an unbounded denomination set, unbounded shortest length implies dissociation, using global maximizers of L*f(n)-n. Neither argument is Lean checked, and neither closes the infinite root by itself. `theory/STRUCTURAL_BRIDGES.md` gives precise hypotheses and the open step.

The finite search received an independent review of every pruning rule and cross-checks of1,141 dynamic-programming queries plus three full small trees. `exhausted` alone does not establish exclusion; empty survivors are also required. The saved B256 summary checks both. New uniform-gap searches suggest the stronger binary-prefix gap bound r after firstextra B+r; this remains conjectural and all finite search must be distinguished from a general proof.

A third shared-runtime lock attempt also exited75 before the compiler started. Auxiliary Lean files remain unchecked; the smoke-test receipt remains only an environment test.

## Formalization checkpoint (2026-12-03, approximately 08:03 UTC)

`formal/MaximumPrinciple.lean` now contains a substantive candidate proof of the reviewed maximum principle, including the explicit cutoff, common shortest representation, and distinct subset sums under the explicit unbounded-length hypothesis. Its exact-definition standalone version and receipt are saved. The first compiler run was still in progress when this snapshot was taken; it had not returned a verdict. Do not count a running or timed-out command as kernel acceptance. The original auxiliary `UniqueSSR.lean` is still separately unchecked.

The independent structural review and proposition interfaces are saved. The first departure A in(2^k,2^(k+1)) forces f(n)<=k by the reviewed maximum principle, while f(2^k-1)=k. The infinite bridge from bounded shortest length to bounded gaps remains open. Two fresh ultra-effort investigators are attacking complementary parts of that precise gap.

Runtime wrappers now explicitly retain their flock descriptor through bubblewrap using `--sync-fd 8`; the hardening receipt records that change. Future checks must use the hardened wrappers. The initial running read-only check predates this wrapper hardening; retain that provenance and do not infer an exclusive build lock from it.

## Verified auxiliary milestone (2026-12-03)

The complete `formal/MaximumPrincipleMinimal.lean` now exits0 under pinned Lean4.33.1. SHA256: `ed15b98062bef682f98ed89620af32be8c4991e80f2f112c0375ab2bca325c21`. The final theorem `OMA.CoinMaximum489584.distinct_subset_sums_of_unbounded_length` uses only `propext`, `Classical.choice`, and `Quot.sound`. The successful log, source, exact receipt, compiler/package manifest and independent root review are saved. Narrowing the imports resolved the full-import I/O bottleneck. The copied problem definitions and complete auxiliary proof body match the canonical candidate exactly.

This certifies the conditional maximum-principle bridge. Its unbounded-shortest-length hypothesis remains explicit. It is not an official root check, a root solution, an upstream PR, or an accepted reduction. The full root still has no proof.

Fresh work in `uniform/` proves local record bounds, an exact binomial-volume restriction, tail length bounds from nearby coins, binary saturation around sufficiently large coins, and an order-two exclusion. `fresh/BOUNDED_RANK.md` proves a periodicity and stabilized tail-gcd restriction on bounded-rank UniqueSSR systems via an invariant mean. The papers received independent mathematical review, but these later results are not Lean checked. The period-one branch with eventual rank at least three remains unresolved. `fresh/LOCAL_OBSTRUCTIONS.md` records the precise obstruction to the attempted descent.

Public duplicate searches refreshed at08:03:47UTC returned no matching open proof title/body or exact path. The board, brief and pending APIs remained inaccessible. No external lease is claimed and publication clearance is incomplete. The internal w05 target claim was last renewed at08:15:49UTC in control revision990; always refresh live ownership.

## Checked quantitative bound

The complete `formal/GlobalLengthBound.lean` passed pinned Lean 4.33.1 with exit 0 on its first actual compiler invocation. The earlier attempt exited 75 before the compiler started because the common lock was occupied. Exact source SHA256: `31389ff813c95dbf69ac15602cb8f6f1666af449f399dc2b4b0cd9242b977712`. The file preserves `MaximumPrincipleMinimal.lean` verbatim and adds two theorems: an explicit squarefree shortening bounds all score maximizers below a threshold, and a finite-prefix length bound then holds globally. The original checked source is unchanged. The receipt, log, reproduction script and root review are saved. This is auxiliary kernel verification, not the full problem or an official checker acceptance.

`fresh/RESIDUE_CONSTRAINTS.md` and its independent review refine the paper obstruction: the zero-residue eventual rank is at least three; the finite residue profile contains a binary block. Neither a nonbinary period nor period one is excluded in general. No full proof, submission or merged result exists at this checkpoint.
