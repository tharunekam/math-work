# Fixed three-ring exact counterexample audit

A disjoint extension of the earlier two-ring and unequal-ring work. This audit covers 80 fixed boards, not continuous radius or phase parameters. For m = 3, 4, 5, 6, 7, use three regular m-gons about a common center with radii (1,2,3), (1,2,4), (1,3,4), or (2,3,5). The first ring has zero phase; the other two each independently have zero phase or a half-step pi/m. Include the origin as an optional site. Rotations and positive common scalings preserve the result. All subsets of size at least five are included; some use all three rings and others do not. No inference about arbitrary triple rings or the unrestricted theorem is claimed.

For zeta = exp(pi i/m), a point r*zeta^a has squared distance to s*zeta^b equal to r^2+s^2-r*s*(zeta^(a-b)+zeta^(b-a)). Equality of distances is exactly equality of the corresponding integer polynomial residues modulo the cyclotomic minimal polynomial Phi_(2m), since squared distances are nonnegative and zeta is primitive. Thus no floating point or tolerance is used. Positive radius rings are disjoint, the origin is distinct, and every off-diagonal squared distance is checked nonzero.

The main search traverses increasing subsets recursively and maintains a histogram of unordered-pair multiplicities. At each subset of size n it sums histogram bins 1 through n. It counts every subset exactly once, verified against binomial coefficients at each board and cardinality. The independent replay constructs powers by a separate integer recurrence, then enumerates subsets by a binary reflected Gray code and scans every color count directly. The generated palettes match byte-for-byte and all 960 result rows match byte-for-byte. Both use SymPy's cyclotomic polynomial; the replay does not independently verify cyclotomic polynomial generation.

## Reproduction

Use Python 3, SymPy 1.14.0, and a C++17 compiler (tested g++ 14.2.0). Run python generate.py, then python replay.py. Generated output hashes:

- palettes.txt: 6deaeffefa7c663152aef1de604f64508bac5a37f8de0f375ba6c7be6f96dea5
- manifest.json: 04bb5dc81dc31bb9321899c3c713195e020c746cb1cdc4078aecd6bff00bdcf0
- results.tsv and replay.tsv: 4e337197a973a13e1d7b145169338b868be7c7dd8efcd2ae64a8e9ccb828f11c
- receipt.json: f699f33e84e4d8cfde955355ad0ab689bf1ecf9697419bf2c5a5b08e4dd807e2

76,403,248 subset instances, zero counterexamples, minimum rare count 2. The 80 boards need not be inequivalent, so this counts instances rather than unique similarity classes.

Status: EXACT_COMPUTATIONAL_EVIDENCE, not a Lean theorem. No sorry or axiom audit applies to these programs. Both unrestricted canonical assertions of OMA.S_erdos_132.main remain open (2 root obligations). This independent evidence does not alter the active integration branch or assert a publishable child.

## Deconfliction and publication follow-through

Base W50 head 62e5c8c7793dcead014688dbca66cb60e0e1ec36; registry bef6e1304897cb302a8230726ee03f7969266f36 retains W50 root owner w50-erdos132-20261204, generation 1, expires 2026-12-05T15:03:57Z. No separate child or root claim. W116 ready phase is released but its five-file packet is already enrolled with the signed publisher (math-work PR #262; enrollment at W116 head a4061ba64cc0b763cf013d336594c2ce78c68a59). The exact submission fork head remains 37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8; exact-head upstream PR query returned empty. The all-author audit 47521973029 was still running, job 145680109038; log retrieval returned BlobNotFound and no artifacts were present. Targeted open-PR searches returned no results, not exhaustive deconfliction. Direct live pending and signed receipt endpoints were inaccessible, so no claim of clearance, no manual filing and no duplicate signed entry. Retain the existing READY_FOR_PUBLISH packet. The existing second-distance PR #198111 remains open, as does #125812 and false-step issue #196887. Canonical main fad68435381a8d6224baa1d8f4e9901fd646c8be returned 404 for the seven-site proof path. Gates 47523415371 and 47523565083 were queued on inspection. No new publication or merge claim.
