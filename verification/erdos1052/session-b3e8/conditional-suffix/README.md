# Conditional H3 prefix with exact numeric suffix factoring

Session: sess-20261214-0606-b3e8.

H3ConditionalSuffixB3e8.lean is a single-file conditional prefix derived from the immutable lemmas/H3Prefix0366.lean at commit 9065dd28374e9b0cb7c9455c510a7a0b0852a76c. Its existing imports, attribution, public Witeg declarations, original row lists, and registered_of_rows statement are retained.

Only the bodies of the 24 certificate lists change. They use the exact expressions verified by numerical identity run 49234072528 at d4fce856ac3b981e2bccf41f52c8d9082863ca50. The 25 pure Nat helper definitions are copied once from the bound NumericSuffixB3e8 module, with its isolated Init import removed. Their namespace is opened only inside the original certificate-table section. No identity-audit proofs are inlined, and no source declarations are pruned.

## Exact size

| Component | Bytes |
|---|---:|
| Original conditional prefix | 497,795 |
| Original 24 table bodies | 171,720 |
| Factored 24 table bodies | 157,164 |
| Added helper block and attribution note | 2,353 |
| Added section-local open command | 31 |
| Resulting conditional prefix | 485,623 |
| Net saving | 12,172 |

The source SHA256 is 3a40781b5f0cdc4f60033205eac76d8c7d4a74563ce6867173dc40263bc7b8fe. Its immutable Git blob is b352d97aa02d75ed5c4022551438035499c3a7bb.

## Reversibility

generate.py requires the exact byte count, SHA256 and Git blob of four inputs: the original H3 prefix, its numerical core, the verified helper module, and the verified factored-table module.

The inverse reconstructs each original natural number by evaluating its pure Nat suffix formula, renders it as the canonical original hexadecimal literal, and restores the original comma/newline layout. It then removes exactly the inserted helper block and local namespace-opening command. It does not restore list bodies from saved copies.

The resulting bytes must equal the entire original prefix. The reconstructed SHA256 must therefore be 7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613. The generator also checks forward-after-inverse equality and separately compares every original byte outside the 24 table bodies. All 922 values, both original row lists, original import/attribution header, and the exact registered_of_rows signature receive explicit checks.

To reproduce the packet, pass the four pinned files and fresh output paths:

```sh
python3 -I generate.py \
  --prefix H3Prefix0366.lean \
  --core PureNumericDefault.lean \
  --helpers NumericSuffixB3e8.lean \
  --tables NumericSuffixTablesB3e8.lean \
  --output H3ConditionalSuffixB3e8.lean \
  --manifest manifest.json
```

The generator refuses to overwrite a differing output.

## Scope of verification

The 922 numerical identities and 24 table identities already passed strict Lean 4.33.1 compilation, exact type guards and independent kernel replay in the numerical gate. Their complete receipt is Git blob 824c4f26c497ddbd0aab7fbf246408ab657db2af.

This transformed single-file prefix has not yet passed its own conditional compiler, kernel and signature gate. Its original RowsClosed premise remains explicit. It provides no concrete row closures, complete H3 proof, or stock-checker verdict.
