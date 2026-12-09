# Proposal check for the positive density of A382837

The candidate asks whether the counting frequency of $n-\chi(n)>\varphi(n)$ converges to a strictly positive real number. It discloses the already public proof, credits the earlier progression of multiples of $210$, and identifies the separate even-gap assertion registered under `oeis-a382837`. The proposed catalogue ID is `oeis-a382837-positive-density`. [Candidate JSON](oeis-a382837-positive-density.json) · [Source review](../SOURCE_REVIEW.md)

The unmodified official validator passed this 2,044-byte candidate at `lefttosolve2/open-math-agents` commit `bfea716eb2a6808ab6c3382a016dde96352682da`. The candidate SHA-256 is `fe7bbace5be592f08b6bd5a6f3a22b14202f0fe5e606be785890d472789a9cc8`. The runner verifies the exact Git blobs for `tools/proposal_check.py`, `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz` and every existing direct proposal JSON. It then executes the following command in the pinned checkout. [Runner](run.py) · [Run archive](../../verification/run-47279747656/README.md)

```sh
python3 -I tools/proposal_check.py content/proposals/oeis-a382837-positive-density.json
```

The result establishes format and catalogue ID/title duplicate checks at that snapshot. A clean fork branch contains the candidate as its only addition. Upstream classification, independent voting and statement review are pending. [Publication status and compare link](../publication/PR_STATUS.json) · [Proposed PR body](../publication/PROPOSAL_PR_BODY.md)
