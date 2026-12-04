# Paired parity-certificate comparison: original I / candidate J

This is a **diagnostic-only, uncompiled** source packet. It compares the original full-V4 certificate prefix with the revised full-V5 certificate prefix under the same existing bounded policy. It does not replace the full Pattern 26-report or full bridge 191-report requirements.

| Prefix | Role | Exact source origin | Last theorem | Reports | Bytes |
|---|---|---|---|---:|---:|
| `PatternPrefixIReview` | Original baseline | V4, `3a42f9fb…` | `transposeRows_parity` | 4 | 20,970 |
| `PatternPrefixJReview` | Revised candidate | V5, `8e5d585d…` | `transposeRows_parity` | 4 | 23,353 |

Each includes exactly `catalogRows_size`, `transposeRows_size`, `catalogIndex_bounded`, and `transposeRows_parity`, together with the original data and definitions needed by that prefix. Both retain four progress markers and add four explicit axiom reports. They have distinct closed namespaces, `Packing35.PatternPrefixIReview` and `Packing35.PatternPrefixJReview`, and import only `PhysicalSymmetry35Review`.

The retained data, definitions, first three proof bodies and all four statements are identical between the prefixes. The sole executable difference is the fourth theorem's proof. I decides the generated-array equality. J decides a Boolean `List.zipWith`/`List.all` certificate over the literal rows, then derives the same equality using indexed array lemmas and extensionality. Historical status comments differ because the source revisions differ.

## Why this boundary

Actual full V6 run **47274716696** failed in Pattern V4 after 890.105 seconds, exit -9, with an OOM-kill event and empty output. Later run **47279022803** tested F/G/H prefixes, all of which include the complete eight-theorem parity block. Each stopped at its 180-second module timeout, exit -15, with empty output and zero recorded memory events. Neither run identifies an internal failed command.

The present comparison stops immediately after the first new parity certificate, instead of repeating several longer prefixes that share an unisolated early computation. It tests both the original boundary and the proposed replacement. No certificate result or performance improvement is assumed in advance.

The exact receipts are retained under `reference/`:

- Prefix timeouts: 26,039 bytes, SHA256 `58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179`.
- Full V6 failure: 55,623 bytes, SHA256 `bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`.

## Planned bounded request

Geometry23 + PhysicalSymmetry37 + I4 + J4 gives **four modules / 68 unique reports**. Each certificate prefix keeps the existing **180-second cap**. The trusted runtime, source policy, original-statement authentication, axiom gates and global limits remain unchanged. Root owns any hosted launch; this packet performs none.

If J completes while I does not, the recorded outcome would demonstrate that the revised four-theorem prefix finishes under the same cap. It would not establish acceptance or a resource bound for the remaining 22 Pattern statements. If both complete, subsequent investigation must move beyond this boundary. If either fails, its actual diagnostics and stop reason must be used without reclassifying timeouts as OOM or guessing an internal failed command.

## Exact source provenance

`prefix-construction.json` has separate `baseline_v4` and `candidate_v5` origins. For each prefix it records the full-source hash, exact byte/line cut, retained-prefix hash, single namespace rename, ordered reports and closing suffix. I cuts V4 at byte **20,484**, line **776**. J cuts V5 at byte **22,867**, line **821**.

The V5 full candidate is separately frozen in `c3333-pattern-normalization-review-v5`, manifest SHA256 `52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b`. Its exact source, manifest, complete proof diff and independent focused proof review are retained as references here. The review is source-level evidence, not kernel acceptance.

## Narrow verification

```sh
python3 -B c3333-pattern-prefix-diagnostic-v4/verify_static.py --check-manifest
```

The checker reconstructs both exact prefixes, verifies identical retained data/statements/first-three proofs, checks their distinct namespaces and all eight reports, binds the genuine failure receipts, and verifies the final manifest. It runs no Lean, solver or network operation. All full-target and kernel-acceptance flags remain false.
