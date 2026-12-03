# Independent exact-head acceptance review for MO 121687

**The unchanged official checker accepted the proof at worker commit `e52182a778c99a4419f0a40fe568cee0e38751f5`.** The single attempt finished on 3 December 2026 at 13:40:42.849324 UTC with exit code 0. The full run took 962.593 seconds. The raw verdict identifies the canonical proof file, the prerequisite `statements/mo-121687.lean` and the guarded target `type_of% @OMA.S_mo_121687.main`. The final axiom audit lists exactly `propext`, `Classical.choice` and `Quot.sound` for `OMA.solution`.

I independently read back that commit on the remote worker branch and in the verification checkout. The 512,763-byte proof is committed at `proofs/mo-121687.lean` as Git blob `6bb7af4318c4aa56e67250c4e80486bcceb6f5c4`. The registered statement is committed at its canonical path as blob `02d87847b946ca29d76e209a5e2dbc47a0b9c3a7`. I verified the working bytes against the twelve Git-tracked paths and the thirteenth materialized input against the two Git-tracked catalog parts. Their ordered concatenation is byte-identical to the canonical gzip, blob `7668ef6da2e272c866a4a99fba4a81da7de9c635`. The receipt correctly identifies that gzip as untracked at its materialized path.

The manifest is itself committed at the verification head. All thirteen SHA-256 values agree in the manifest, the runner's before-and-after records, and my independent readback. I checked the canonical tool and data Git blobs at checker revision `44a1159e8f69cbc6cfe55a29d78b653311f39c25`, as well as the runtime wrapper, monitor and runner hashes. The monitored working directory, checker arguments, exit status, raw verdict digest, and final axiom line agree with the receipt. These records establish local `official_checked` evidence for the exact proof head.

| Evidence | SHA-256 |
|---|---|
| Proof at the verification head | `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be` |
| Committed effective-input manifest | `1d80451749070e381e2ba24ee57f1962a85f4d0a4f17ffac0ec98b87dcd3aba4` |
| Before-run input report | `1a5b900662041b3987c26e570ea0910557dc5f8f6d30de047fa2fd84db163385` |
| Raw official verdict, including axiom audit | `413d8c277ebf20374b337864f17bc65a2ccfbe13e22841297e6e728500ae57e4` |
| Wrapper receipt, including the proof head and all final input digests | `c63dcdc42ff26cab8879b5c61285ff1c252351ba9c3ab2e9f5712bf8e2a8a78f` |
