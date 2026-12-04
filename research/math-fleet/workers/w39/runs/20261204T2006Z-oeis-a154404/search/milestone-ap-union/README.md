# Exact finite progression union for Hou–Zeng

The 91 recorded finite arithmetic progressions cover 3,149,727,524 distinct integers in [50,000,000,000,001, 1,200,000,000,000,000]. Each has at least three distinct shifts F_s+C_t, with s≥2 and t≥1, leaving an odd prime. Four long residue families, sixteen held-out residue classes, fifty-six constant-eligibility intervals and three constrained classes make up this union. Membership and overlap are given in complete-union-audit.json. The reconstructed 24,958,289,920-byte witness streams have SHA-256 digests for 878 chunks. The archive retains their receipts. A full replay regenerates each byte.

One search with clipping threshold four found exactly three shifts, at n=436077899932483. Three long families used clipping threshold three, so their logs give a lower bound at this threshold. The individual integer and its explicit divisors are in the separate milestone-heldout-three packet.

Run the following from this directory (ordinary C++20 compiler, OpenSSL development headers and Python 3).

```sh
sha256sum -c SHA256SUMS
python3 -B audit_raw_packet.py
python3 -B aggregate_exact_union.py receipts.json.gz | cmp - complete-union-audit.json
python3 -B audit_nine_offsets.py . | cmp - nine-optimality.json
g++ -std=c++20 -O3 bulk_witness.cpp -lcrypto -o bulk_witness
python3 -B audit_raw_packet.py --replay plateau-picked-001.jsonl
```

The archived receipt names are the keys of the gzip-compressed JSON object. Each value is the exact standard output of its replay. A long run uses four million progression members per chunk. Each byte-stream record contains a count clipped to three or four followed by that many fixed-width slots, holding distinct shift indices in little-endian order. Empty slots hold 65535. The first four-million-member chunk in each of the sixteen long-family segments was regenerated, and 258 positions in each chunk received independent full enumeration of prime shifts with SymPy. These samples total 4,128 progression positions. The common family also received an independent complete first pass; the other three families have the full stream receipts, chunk replays and independent samples.

The nine offsets from three known exact-three examples can all be covered by proper odd prime divisors with n≡356 modulo 455 once n≥1,548,138,400,724. Three distinct odd primes are necessary to cover these nine shifts in a single residue-compatible assignment. The verifier checks every five-element subset and its complement, then directly evaluates the attaining residues. Other offsets still supply prime representations in the checked classes, including the class selected by requiring all nine divisors.
