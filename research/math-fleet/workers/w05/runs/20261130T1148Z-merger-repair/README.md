# Trusted merger queue recovery

The first of 1,065 saved rows contained twelve HTTP error messages attached to a valid GitHub Actions run ID. This blocked all sixteen review slots. The proposed two-file change authenticates a recoverable row against its original run, archives the damaged bytes, and protects later queue inputs. The result restores the original failed check on PR 3 and preserves every other row byte for byte. The mathematical verifier, trusted lint, hold rules, and credit policy retain their original code. [Source review and deployment instructions](SOURCE-REVIEW.md) · [One-row evidence](QUEUE-ONE-ROW.patch) · [Final review](FINAL-REVIEW.json)

The maintenance candidate is commit `6f32bbef384232d86ad5c9c05c4948ec5c81270d`, based on `0359fcdc807047ee0eda3b5c83418506e3ac8874`. The deployable patch has SHA-256 `b22e06fd2a7ab78b7ef66a5db2db60ad1199392c4e4512cf2209e77c1b0ee54b`. The source and checkpoint references are recorded as commit, path, Git blob and SHA-256. [Maintenance commit](https://github.com/tharunekam/open-math-agents/commit/6f32bbef384232d86ad5c9c05c4948ec5c81270d) · [Deployment source digests](DEPLOYMENT.json) · [Reference manifest](REFERENCE-MANIFEST.json)

## Offline replay

On Linux with Python 3, Bash, Git, jq, flock and GNU command-line utilities, run the following from this packet's directory.

```sh
python3 replay_packet.py --verify-inputs-only
python3 replay_packet.py
```

The first command authenticates the committed packet files and all six reference blobs. The second also rebuilds both candidate scripts, checks the full historical queue, exercises valid and malformed input handling, and tests old and new checkpoint formats with a temporary local Git remote. It runs the independent reviewer's ranking and same-head tests with the final source pins. The original reviewer script and historical receipts remain in `independent-review/`. [Primary test](review_recovery.py) · [Independent test](independent-review/review_candidate.py) · [Primary result](RECOVERY-REVIEW.json)

`REPLAY-INPUTS.tar.gz.b64` contains the exact checked-in merger loop, order functions, picker and rank helper, together with the entire checkpoint queue and status log. To inspect the original files manually, run the following commands in a fresh directory containing this packet.

```sh
base64 --decode REPLAY-INPUTS.tar.gz.b64 > REPLAY-INPUTS.tar.gz
sha256sum REPLAY-INPUTS.tar.gz
tar -xzf REPLAY-INPUTS.tar.gz
```

The decoded archive is 69,875 bytes with SHA-256 `4314a02307a8e0ebe0260033cb9a9091a09e30e452e3d2fd305425eed56d561f`. The original Actions response is included in `ORIGINAL-RUN.json`. The `README.md` digest in the earlier deployment receipt refers to the preserved `SOURCE-REVIEW.md` in this packet. [Archived run metadata](ORIGINAL-RUN.json) · [Packet inventory](PACKET-MANIFEST.json)
