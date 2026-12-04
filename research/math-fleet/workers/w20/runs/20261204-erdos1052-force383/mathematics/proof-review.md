# Erdős 1052: why 383 must occur in this residual support

This note concerns the registered `H2` reduction proved by `OMA.solution`, not the parent Erdős problem. The exact target path and type are recorded in `submissions/clean-single-file.request.json`.

The starting data are a prime `p ≥ 2^200` with `p ≡ 2 (mod 3)`, a finite set `R` of primes at least 107, `127 ∈ R`, and `r ≥ 199` for each other member. The balance is

`(2^p + 1) ∏(r+1) = 2^(p−20) · 1062153 · ∏r`.

The target says `383 ∈ R` and `r ≥ 414` for each member other than 127 and 383.

## Where to read the proof

1. `FleetInitialSupport.no383_root_split` reduces absence of 383 to two unconditional counterexample states, distinguished by membership of 281. The witness carries the residual balance, a reserved prime, and the remaining support. It is not supplied as an outside numerical assumption.
2. `FleetCertificate.children_sound` shows that a real counterexample at a branch persists at an enumerated child. Select its least residual prime `r`. The balance and divisibility give `r+1 = 2^a d`, where `d` divides the state's odd budget. A proved ratio bound limits `r`. The finite enumeration includes the corresponding `d,a`, and removing `r` gives the child witness. A proposed composite is discarded only through a valid compositeness implication; the argument does not assume that all unmarked candidates are prime.
3. The leaf proof compares the Euler product required by the balance against an upper bound from terminal primes. Joint odd parts of the terminal costs divide the remaining budget. A singleton token is charged its own price; a composite cost draws on at least two prime tokens. Pure powers of two are handled separately. `Witness.false_of_nonpure_cap` and the two sound leaf tests turn a strictly insufficient bound into an actual contradiction. The fixed-point and cached computations in submitted code are integer inequalities justified by those lemmas.
4. `FleetCertificate.ForestChunks.no383_initial_absent` and `.with281_initial_absent` apply the branch and leaf proofs to every state. The submitted checker compares each proposed split against the **entire ordered list** returned by the branch function and checks each short group with Lean kernel reduction. Certificate construction and Python replay supply no axioms. `FleetInitialSupport.solution_of_root_exclusions` then rules out absence of 383.
5. Once 383 is present, product monotonicity in the original balance gives `51539607552 (r+1) ≤ 51664184073 r` for any other `r` except 127. It is false when `r ≤ 413`; `FleetGapAfter383.gap_after_383` gives the required bound.

## Evidence for the two finite cases

| Under 383 absent | Initial tokens | Exponent | Initial lower bound | States | Research checker |
|---|---|---:|---:|---:|---|
| 281 absent | 3,3,3,3,31,47,127 | 27 | 414 | 6,889 | [exit 0, 309.509 s](https://github.com/tharunekam/math-work/actions/runs/47305214122) |
| 281 present | 3,3,3,31,127,281 | 28 | 681 | 39,903 | [exit 0, 1,243.190 s](https://github.com/tharunekam/math-work/actions/runs/47307243733) |

The [exact-signature integration check](https://github.com/tharunekam/math-work/actions/runs/47292796789) establishes that these two exclusions suffice. Both root receipts report only `propext`, `Classical.choice`, and `Quot.sound`. Those are independent research checks. The [official checker accepted the assembled theorem](https://github.com/tharunekam/math-work/actions/runs/47307452527) at `2d607456481223c3a3ff081ae33a2e5cee688934` with exit code 0 and only the three axioms above. Its proof SHA-256 is `9eb627e33acc125024c18639a52ff51dd33b12580da5184e41dcfdf58e4075c4`.

## Rechecking the file for submission

The first recheck of the warning-clean file on the single-file branch passed canonical lint. Its scoped checker process received SIGTERM after 605.184 s and left no verdict ([run 47312552786](https://github.com/tharunekam/math-work/actions/runs/47312552786)). That receipt has no cgroup samples establishing a cause.

The [complete clean-tree proof with synchronous private definitions](https://github.com/tharunekam/math-work/actions/runs/47315390050) was accepted on base `5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6`. The single addition had SHA-256 `306ac29fcc17fefd63c8b83b0a807ff1d6b4d152b58b602373f0b41675393735` and tree `dd3f1072b04b8f0b8b0d588b5dd14643ee842382`. The unmodified checker exited zero in 1,597.625 seconds with empty stdout/stderr, an accepted verdict, and the three permitted axioms. Its verdict log tail contains style warnings about private definitions of propositions. The sampled cgroup limit was 6,442,450,944 bytes (6 GiB), the recorded peak was 3,995,467,776 bytes, and the sampled OOM-kill counter stayed zero. The exact verified source, official receipt ZIP, and ready-to-post title/body are preserved at `verified/clean-47315390050/`, `receipts/clean-sync-def-47315390050.zip`, and `submissions/verified-clean-syncdef/`.

The current production-cache check is [run 47317723865](https://github.com/tharunekam/math-work/actions/runs/47317723865) at upstream commit `5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6`. Its projected single-file tree is `407b8a93b614882386c8cce8dcb2131afe2d181e`, with proof SHA-256 `7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be`. In this version 579 private proofs are expressed as abbreviations so that Lean checks their bodies synchronously; the candidate's public theorem and finite checks are unchanged. The two trusted Formal Conjectures base libraries are built before the file check, following upstream's cache policy. No OMA reduction or submitted source is precompiled. The run is pending and does not stand in for the earlier official acceptance.
