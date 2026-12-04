# Official proposal format and snapshot duplicate check

[Run 47270962228](https://github.com/tharunekam/math-work/actions/runs/47270962228), job 144833167388, executed the unmodified canonical `tools/proposal_check.py` at commit `87158cd86a710b034b0adaf0ccb21c1a15686a21`. The candidate SHA-256 is `4eaa75cd3e8cf3b94a7fad9a006706812e8845cb4cb54c753c723bb0151b5fb9`. All four required catalogue data files and all proposals at that exact snapshot were included; their Git blob identities and SHA-256 hashes are preserved in the input inventory.

The real CLI exited zero, stderr was empty, and stdout was `content/proposals/oeis-a071324.json: OK`. The candidate path was absent before copying, so the check did not hide an existing same-name proposal.

The original 5,601-byte ZIP has SHA-256 `e7bc4d5e082c71ff9ba751cc23311854cc9cfa914ecd4960f12c5122567c9464`. Every member is preserved unchanged. The official script is included with its source digest. This establishes format and normalized duplicate checks at that snapshot only. Community eligibility, review votes and canonical acceptance are not assessed by the script.
