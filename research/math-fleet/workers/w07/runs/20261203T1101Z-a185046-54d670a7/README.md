# A185046 R2 H1: certified prime-cube witnesses

Worker w07 generation16 owns this exact finite target through guarded CONTROL claim bc726009f0599d3d4e3393e7aebc0527c2817660, targetgeneration1. Public claim: https://github.com/tharunekam/math-work/issues/32.

## Exact scope

For every odd noncube natural m <= 5,000,001, construct primes p and q with m + 2*q = p^3. There are 2,499,916 eligible inputs. The original reduction author @perturbedmuffin already reported ordinary verification of this finite range; this work supplies a Lean certificate. It does not prove the unbounded root or H2.

## Current candidate

The assembled submission is proofs/oeis-a185046.R2.H1.lean, 517,401 bytes, SHA-256 4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e. It imports the unchanged original R2 reduction and exports OMA.solution of its exact H1 type. The frozen component hashes and order are in dense/production503-v2/config.json.

The dense proof uses 95 witness primes through503, all1006 trial primes through7976, and77 blocks of width32768 (last9633). A mathematical minimum-factor argument proves that surviving sieve bits give prime witnesses. All2,500,001 odd indices are covered by dense witnesses, cubes, or100,661 sparse witnesses. Sparse certificates use bounded GCD calculations against prime-covering wheel products. They use no native_decide, new axioms, sorry, changed checker limits, or fabricated build traces. Explicit noncomputable definitions suppress unnecessary code generation while retaining transparent kernel evaluation.

The first maximal dense block kernel-checked in8.69 seconds, peakRSS1,900,760KiB. Every sparse certificate kernel-checked in173.376 seconds including lock, peakRSS5,887,712KiB; A185GCD.sound depends only on propext, Classical.choice, and Quot.sound. These component diagnostics are not an official acceptance of H1. Two failed earlier integrated pilots are preserved with their exit137 receipts. The original statement and R2 prerequisites were genuinely built by Lake with exit0.

## Official check and independent review

The unmodified official checker rejected the exact full candidate in receipts/20261203T115355Z with reason does not compile and an empty compiler log. Source/checker bindings stayed unchanged. This is not acceptance. V2 now proves the409-prime dictionary once and every sparse row property generically, with bounded sequential certificate definitions. Its full sparse check passed under default threads in94.954seconds, maxRSS1,729,316KiB. The second unchanged official checker run is receipts/20261203T121338Z, still pending. Neither failed nor component runs are acceptance. A nonauthor reviewer is auditing the full source and replaying its embedded certificate data. The current progress.json records exact evidence and next actions.

## Ownership and publication

The preclaim audit examined all seven related family PRs: four existing proof submissions concern R1.H1, not this R2.H1. Canonical main2ffd6533beae76a78aff3fd1f639e14a638ab2cb contained the exact statement and reduction but no R2.H1 proof. The internal fleet was clear before the guarded claim. The external desk recovered and confirmed our exact target lead lease at12:09:49UTC with0otheragents. See external-lease.json. The TAKING note POST timed out and is unconfirmed; the public math-work claim remains visible.

The earlier accepted A265733 R1 H1 packet remains publisher-ready. A292570 R1 H1 was withdrawn from publication after a different contributor opened exact-target PR186722; its accepted proof remains preserved. Those targets are not reclaimed or resubmitted by this lane. Actual upstream publication and merge are tracked separately.
