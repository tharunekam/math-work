# Bounded n=28 restriction inventory and search estimate

**Scope:** no GF(2^28) tables were allocated and no dimension-28 candidate was searched. This is a proper-subfield computation and an arithmetic candidate list for OEIS A401119. The list has 20,384 nonstandard classes, not 20,384 positives.

## Proper subfields and counts

The target modulus is 268,435,455 = 3·5·29·43·113·127. Its 132,765,696 units form 4,741,632 Frobenius orbits (each of size 28). Grouping also by inversion gives 2,370,832 classes. There are 32 inversion-fixed Frobenius orbits before restriction: d^2 is a power of 2, each even exponent 0<=k<28 has 2^6 CRT square roots, and odd k have none modulo 3.

The maximal proper subfields are GF(2^14) and GF(2^4). Together they cover the smaller dimensions 1,2,7 that divide 28. The restriction check uses ordinary global D1 fiber counts. In GF(2^14) the primitive polynomial is integer 16427; in GF(2^4) it is 19. Rabin and multiplicative-generator checks passed in each field.

| Stage | Result |
|---|---:|
| GF(2^14) unit exponents | 10,584 |
| GF(2^14) Frobenius+inverse classes checked | 380 |
| GF(2^14) retained exponents / classes | 182 / 7 |
| GF(2^14) individually certified six-input rejections | 10,402 |
| GF(2^4) retained exponents / unit exponents | 4 / 8 |
| n=28 unit lifts of retained GF(2^14) residues | 2,283,008 |
| Units also passing GF(2^4) | 1,141,504 |
| Retained Frobenius orbits / Frobenius+inverse classes | 40,768 / 20,386 |
| Standard Frobenius orbits / Frobenius+inverse classes | 3 / 2 |
| Remaining classes | **20,384** |

The three standard representatives are 16,513 (Bracken-Leander), 44,915,381 (its inverse orbit), and 134,217,727 (inverse). Their status here is the published-family/arithmetic designation; this bounded run does not certify the positive spectra at dimension 28. The three-orbit prediction is the n=4 mod 8 branch of the conjecture.

Every rejected *subfield* exponent has its own six-point witness. Across the two proper subfields the verification recomputed 62,436 ordinary full powers using polynomial multiplication with carryless reduction independent of the log-table search. Passing subfield classes were exhaustively scanned at every pair {x,x+1}; no surviving higher-dimensional exponent is certified by this necessary condition.

The pure-JavaScript scripts took approximately 0.13 s for both grouped restriction screens, 1.68 s for every individual subfield witness and independent replay, and 1.92 s for the lifted arithmetic inventory in the session V8 engine. Timing is indicative, not a formal gate. The assembled Node program also ran directly and exactly reproduced the archived Git blobs.

## Resource estimate, not yet benchmarked at dimension 28

A direct port of the n26 log-table engine needs (2·2^28-1) uint32 entries, almost exactly 2 GiB, before samples and collision storage. Its advantage is simplicity; its peak RAM makes simultaneous processes unattractive on a shared host.

A lower-memory alternative is a quadratic extension K[u], K=GF(2^14), u^2+u+eta=0 with a checked eta of absolute trace one. Every nonzero x factors uniquely as y*z with y in K^* and z in the norm-one subgroup of order 16,385. Explicitly y=sqrt(N(x)) and z=x/y. The subgroup orders 16,383 and 16,385 are coprime. A table of only 16,383 subfield powers and 16,385 norm-one powers, plus their small logarithm dictionaries, suffices to compute powers. This is a proposed algorithm, not code run in this checkpoint.

For b!=0, its additive representation determines its two multiplicative-component logs. CRT combines them into the log relative to the product of the two subgroup generators. Frobenius then doubles this total log modulo 2^28-1. This recovers the n26 output-orbit method without storing a 2^28-entry log table. In this model norm(A+Bu)=A^2+AB+eta*B^2. Take care not to reuse u^2+u+1: since 14 is even that polynomial splits in K. Record the chosen eta, subgroup generators/order checks, input generator, and each six-input collision, and verify the ordinary full exponent independently.

At a 524,288-pair cap, five uint32 entries per sampled pair cost about 10 MiB, and a flat two-times-oversized output table with three uint32 fields costs about 12 MiB. The two small field tables, hash overhead and scratch should still permit a target below 64 MiB per process; actual RSS must be measured. A conceptual triple-collision scaling from n26 suggests around 1.5 billion tested pairs for all 20,384 classes, but the implementation constant and tail distribution are unknown. The bound if every class reaches the suggested cap is 10,687,086,592 pairs. This is not a runtime guarantee or an authorization to start the campaign.

Recommended next gate: implement/review the low-memory method, benchmark at 16 stratified representatives with a 524,288-pair cap and a 120s external hard timeout, record actual RSS and CPU, and independently verify every collision. An unresolved representative stays unresolved. Choose a finite aggregate campaign cap only after these measurements.

## Replay

```bash
mkdir -p reproduced-n28
node full28-restriction-inventory.cjs reproduced-n28
git hash-object reproduced-n28/full28-restriction-results.json reproduced-n28/full28-residual-candidates.txt
```

Source blob: `a145021a69398beedcbb26c0809fed67e1e71211`. Expected output blobs, in order: `6cd28c31a726d4e4937c9afb95e9ba5968e36ba5`, `2e5bc94c42ae2343639d16934484a24847432c65`. Candidate list SHA-256: `acbb6e8dbd0f20c206e78c4e7c658717d474c0fc0df9a41de7d426ace0da5830`.
