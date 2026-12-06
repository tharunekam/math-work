# Independent four-envelope audit, 2026-12-06

Original public-only Actions artifact: https://github.com/tharunekam/math-work/actions/runs/47625157220/artifacts/15984121616 (18,324 bytes, SHA256 0ae2a6ff1d887254ce1711fb7ef6a02f8b4475d5c6d0bb413dc39727b8d5cbcb).
Original job 146004849658 succeeded at its published verification ref c3ab07d39948c7e578a8db3ab8b06aed4c45e205.
Run independently with Python 3 and cryptography 46.0.4: python3 verify.py original.zip.
Actual independent output is retained unchanged in independent-output.json (exit 0, 0.0036217509999687536 seconds inside the verifier).
All 20 ZIP member CRCs, 10 observation hashes, four RSA-SHA512 SSH signatures, 12 signed file-entry hashes, and eight within-batch hash links passed. Four one-byte manifest alterations failed verification. The key is the public key recorded by the original 200 response. The digest field sigDigest is over decoded SSHSIG binary, not the ASCII armor. This is independent authentication of captured public records, not a fresh signature or new filing, nor a proof checker. The earliest-queue observation applies only to four requested paths at 10:53:16 UTC. Other eight entries are authenticated but not asserted earliest. Canonical commit c9fb3b6d83a450096f4325113516a49ad83bf59a had none of the four targeted paths. No registry phase or publication change is implied. The original ZIP is still in the Actions artifact; this support commit retains the verifier and exact stdout, not a second ZIP copy.

The current publisher manifest at 692b2e4369cd4574795f64c54c336900b5abd8fe was compared against all twelve signed path/blob/digest triples in publisher-bindings.json. No source bytes or source hashes were edited.
