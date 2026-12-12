# First donor replay: preserved import failure

Session: `sess-20261211-2243-7759`.

[Run 48902570281](https://github.com/tharunekam/math-work/actions/runs/48902570281), job `150397084929`, artifact `16584373665`, checked source commit `b4c8cc17dc777c87f0a3f9a59671a870b9af76f7`.

The unchanged genuine canonical roots both staged and built successfully. The first strict candidate compile exited 1 before proof elaboration because the candidate began with `module`, while the registered R4 parent is a legacy module. No candidate object, kernel replay, or named axiom audit was produced. This run remains **failed**; it is not a proof receipt or stock acceptance.

The original 118,571-byte ZIP is retained unchanged, SHA-256 `b5762d5a69199d3ec0fd23261ad11bfa9451213ed1f5de0fc484b77c194ea7a4`. `authenticate.py` validates every member, the 24 raw command streams, the exact failed exit, and the original source/manifest/driver bytes against the source commit. `authentication.json` records those results. The fix changes only the owned candidate to the legacy import convention; the signature file already used that convention and remains byte-identical. Mathematical statements and proofs are unchanged.
