# A382837 proposal validation, run 47279747656

The official `tools/proposal_check.py` returned exit code `0` for `content/proposals/oeis-a382837-positive-density.json` at canonical commit `bfea716eb2a6808ab6c3382a016dde96352682da`. Its only stdout line was `content/proposals/oeis-a382837-positive-density.json: OK`. Stderr was empty. This run checks the proposal format and whether its ID or normalized title already appears in the pinned catalogue. [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47279747656/job/144862153231) · [Process receipt](raw/check-receipt.json)

| Item | Archived identity |
|---|---|
| Research commit | `f7d3bdb5bdeab2be7f7859bbe7fec5c6ac9bcb4c` |
| Artifact | `15814898251`, seven members, 5,913 bytes as a ZIP |
| ZIP SHA-256 | `701e3711a80b98d5dcdf35e2e173eeb12a1e5ba62b89ad4fa5b0456d7962fe87` |
| Candidate SHA-256 | `fe7bbace5be592f08b6bd5a6f3a22b14202f0fe5e606be785890d472789a9cc8` |
| Official validator Git blob | `4b7ee3eb3e81689b81e9865899fd61fd0c2947db` |
| Input inventory SHA-256 | `7be54f4b55345e6b4323b1e07243317954ece2f2562fe54f4c29a07ea60f0ac0` |

The runner matched the validator and all four catalogue files to the pinned Git tree before running the official CLI. The tree contained zero existing proposal JSON files. Independent review checked the ZIP CRC, compared all seven members with their extracted bytes, matched the validator to a separately retrieved upstream copy, and matched the candidate to the disclosed draft. The ZIP records the four catalogue bodies by Git blob, SHA-256 and byte count. Replaying the CLI requires those bodies from upstream. [Original ZIP](artifact.zip) · [Input inventory](raw/input-inventory.json) · [Independent review](independent-artifact-review.json)

The mathematical theorem has its own modular and standalone Lean checks. Community eligibility, voting and canonical acceptance require separate decisions. [Modular proof](https://github.com/tharunekam/math-work/pull/93) · [Standalone proof](https://github.com/tharunekam/math-work/pull/103) · [Proposal status](../../density/publication/PR_STATUS.json)
