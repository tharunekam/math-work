# Delacorte size-20 lower bound · publisher handoff

`OMA.solution : OMA.R_oeis_a261177_R1.H2` certifies a score of at least **51,095,165** using Markus Sigg’s grid of 30 November 2015. The proof establishes H2 only. Size-20 optimality and the root conjecture are separate claims. The prerequisite is `reductions/oeis-a261177.R1.lean`, merged in [upstream #137944](https://github.com/lefttosolve2/open-math-agents/pull/137944).

The [manifest](manifest.json) binds the exact proof, lint result, original official verdict and two recovery verdicts. The three kernel checks report `propext`, `Classical.choice`, and `Quot.sound` for the same theorem. Their distinct audit tokens account for their different JSON hashes. The [original checker job](https://github.com/tharunekam/math-work/actions/runs/46997959481/job/143882413041) accepted the 5,438-byte file preserved under `proofs/oeis-a261177.R1.H2.lean`.

## Resume the existing 21-file batch

The submission fork already staged this exact proof in `oma/batch-20261202-231215-13p`, a 21-file batch based on canonical main at `67ca77ada29928a142248d4adcd84a59ce6b6e37`. Its recorded head is `b20ac3b8c337f53a464f53d3f47913d388bc8078`. Use the [recovery manifest and PR description](https://github.com/tharunekam/math-work/tree/cd80cae64f9f635199170ad51af25df6f5541015/verification/oma-recovery-20261203) and the [fleet submission guide](https://github.com/tharunekam/math-work/blob/main/FLEET_SETUP.md). Keep Actions disabled on `tharunekam/open-math-agents`. The older dossier’s `publish-a261177-h2.yml` is obsolete and must never be deployed or dispatched.

1. Use a GitHub CLI session authenticated as `tharunekam`. In a clean OMA checkout, point `origin` to `tharunekam/open-math-agents` and `upstream` to `lefttosolve2/open-math-agents`. Fetch canonical `main` and read back the batch branch. The following commands are read-only on both remotes.

   ```sh
   gh api user --jq .login
   oma_batch=oma/batch-20261202-231215-13p
   oma_path=proofs/oeis-a261177.R1.H2.lean
   git fetch --no-tags upstream refs/heads/main
   oma_main=$(git rev-parse FETCH_HEAD)
   git ls-remote --heads origin "refs/heads/$oma_batch"
   git fetch --no-tags origin "refs/heads/$oma_batch"
   oma_head=$(git rev-parse FETCH_HEAD)
   git rev-parse "$oma_head:$oma_path"
   git show "$oma_head:$oma_path" | sha256sum
   git ls-tree "$oma_main" -- "$oma_path" reductions/oeis-a261177.R1.lean
   gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
     -f state=all -f "head=tharunekam:$oma_batch" \
     --jq '[.[] | {number, html_url, state, merged_at, head: .head.sha}]'
   ```

2. Match the head with the batch manifest and the H2 blob/SHA-256 with this manifest. Reconcile any PR for the batch, any earlier PR covering this exact path, the prerequisite on current main and the [earliest pending view](https://lefttosolve.com/api/pending?view=earliest) for **all 21 paths**, including other authors. Also check the historical proof-ref head if any PR cites it. A matching proof already on canonical main completes H2. If another PR contains H2, track its disposition and coordinate any revision to the shared batch.

3. If the existing batch is still eligible, follow the [archive’s CLI submission procedure](https://github.com/tharunekam/math-work/tree/cd80cae64f9f635199170ad51af25df6f5541015/verification/oma-recovery-20261203#resume-the-upstream-submissions) with its complete 21-file PR body. Only the batch publisher should submit it. If the batch needs rebuilding after upstream changes, the publisher should start from the latest clean upstream main and use `tools/oma.sh` for the eligible batch. Recheck lint and run the official checker for changed inputs before submitting. Keep coordination files and receipts in `math-work`.

4. After an ambiguous push or PR response, read back the exact fork head and query the upstream PR again before any retry. Record the per-file disposition and verify the H2 path on canonical main before recording a merge.
