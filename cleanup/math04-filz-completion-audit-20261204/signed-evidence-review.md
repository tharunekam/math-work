# Signed root contribution evidence

I verified the signature on the archived contribution certificate for **arxiv-1804.07104**, root PR **140472**, against the PEM key in the separately retrieved site key document. OpenSSL returned exit 0 and `Signature Verified Successfully`. This confirms the site's signed statement about the root proof and its checker policy.

The supplied verifier uses the raw key from `certificate-key.json` and requires the envelope's embedded key to match it. It also checks the issuer, key ID, algorithm, target ID, holder and PR. I independently reconstructed the canonical UTF-8 bytes of the nested `certificate` object using sorted keys and compact JSON, checked that the published PEM and raw Ed25519 key encode the same public key, and verified the signature on those bytes. Their SHA-256 is `538b0b9abf3233d6a87a78af636ece4d7321d8a92a2d6c82b4b42c39fdf1c183`. It matches the verifier's receipt at 02:01:42 UTC on December 4, 2026. Trust in the key's ownership comes from the earlier retrieval of the key document through the site's separate HTTPS endpoint. This review used the archived inputs.

| Evidence | Interpretation |
|---|---|
| Signed problem ID, result `proof`, proof role and PR | The issuer links `tharunekam` to the proof of the root problem in PR 140472. The signed solution timestamp is 2026-12-03 04:31:06.867635 UTC. The later Git merge timestamp comes from the repository record. |
| Signed `checkedBy` field | The issuer attests that its Lean 4 kernel checker checked the result under a policy limiting axioms to `propext`, `Classical.choice` and `Quot.sound`. The exact axioms used by this theorem would require the checker transcript or a separate axiom trace. |
| Signed `firstSolution: false` and allocation of 100% to the holder | These are the site's recorded priority flag and contribution accounting for this certificate. Earlier mathematical work and the inlined H2 proof have separate attribution. |
| Envelope ID `538B-0B9A-BF32-33D6` | The ID sits outside the signed object. In this record it matches the first 16 hex characters of the signed object's SHA-256, grouped for display. The verify URL and embedded key are also outer-envelope fields. |

The signed payload includes no proof blob, proof SHA, statement text, Lean theorem name, checker revision, or raw job output. Linking the certificate to the precise merged source uses the separate PR and blob records. Statement fidelity and novelty review remain separate site processes. This certificate authenticates an official checker attestation and supplies no independent rebuild or review vote.
