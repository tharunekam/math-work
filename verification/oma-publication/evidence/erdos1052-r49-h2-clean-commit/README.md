# Restoring the checked Erdős 1052 submission commit

The Git bundle restores the exact W115 commit on which the second official checker run succeeded. The proof excludes the unitary-perfect-number case in which 65537 is the sole repeated odd prime. The upstream target is `proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean`. [Original W115 proof](https://github.com/tharunekam/math-work/blob/c9735937f9a2651a1cae596016d3f447fdf5514f/research/math-fleet/workers/w115/runs/r49-h2/candidates/8691a62e/Erdos1052.erdos_1052.R49.H2.R1.H2.lean) · [Initial checker run](https://github.com/tharunekam/math-work/actions/runs/47492965060) · [Clean checkout checker run](https://github.com/tharunekam/math-work/actions/runs/47494355926)

| Object | Verified value |
| --- | --- |
| Upstream base | `89611dedd17d43172ecfee92b402d93b3d0cbdcb` |
| Clean submission commit | `1f6ede38a5861e3e270d47477a6ebb3dcd2fc36f` |
| Clean tree | `7df5a7beb07949b9e31b838bf5436c7696d378a0` |
| Proof Git blob | `a9b833d2dde820346c5342fe3ddcbb6f699deafc` |
| Proof SHA-256 | `8691a62ef3dd97b803f5fe7b8d447a25525ed9675f971605677cd4320ccee2bf` |
| Bundle SHA-256 | `c2bd72b01d0a32d225834f9ae8acda7e6e79f5e7f58f1b0589fad1af16fede3f` |

From an `open-math-agents` checkout containing the upstream base, set `bundle` to the local path of `r49-h2.bundle`. These commands restore the original commit and display the complete one-file change.

```sh
git bundle verify "$bundle"
git fetch "$bundle" refs/heads/w119-verified-r49-h2
git rev-parse FETCH_HEAD
git diff --name-status 89611dedd17d43172ecfee92b402d93b3d0cbdcb FETCH_HEAD
git show FETCH_HEAD:proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean | sha256sum
```

The recovery test began with the base available and the target commit absent. It recovered the target commit, then read all 186,958 bytes from its proof path and verified the digest above. The existing signed publisher intake and the prepared fork branch both refer to this submission. [Publisher intake](https://github.com/tharunekam/math-work/blob/bd7249fabc347101f42f204c0b27fec6b3b256ee/verification/oma-publication/ready.json) · [Fork branch](https://github.com/tharunekam/open-math-agents/tree/oma/w115-erdos1052-r49-h2-89611ded)
