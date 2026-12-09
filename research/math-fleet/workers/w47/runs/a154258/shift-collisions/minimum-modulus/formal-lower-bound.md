# Formalizing the arbitrary-prime lower bound

The completed numerical lower bound uses 255 distinct duplicated shifts and 5,148 finite profiles. No nine profile choices cover the sample, even after allowing an arbitrary pair of uncovered positions as one choice. The original verifier visits 2,159 nodes and makes 1,783 capacity cuts. Its mathematical argument covers prime factors of arbitrary size.

The first formal component is `FiniteDivisibilityProfiles.lean`. Eleven theorem proofs connect a prime's exact residue class to the gcd of the stripped differences at an anchor. They establish membership in an iterative finite gcd closure, recover the class exactly from that gcd, exclude zero and one when a nonzero selected difference exists, handle differences of either sign, and preserve divisibility when removed factors avoid the prime.

The closure includes zero as the gcd of the empty selection. Each new value retains the old closure and adds its gcd with every old entry. This gives a direct completeness invariant for the existing finite profile generator. The indexed membership theorem records the exact image-enumeration obligation. The stripping theorem records the exact divisibility-preservation obligation.

Next components are the concrete finite profile data, the covering-certificate checker and its soundness theorem, followed by the prime-progression application. The source currently has no proof placeholders or new axioms. All eleven named axiom audits and native compilation are pending. The whole ten-factor optimality statement and the original universal A154258 statement remain open in Lean.

The existing independent numerical lower-bound receipts and queued 20-module native run remain pinned to their recorded immutable commits. This additional module will receive its own source-specific checker receipt.

The extension defines the finite repeated-division procedure used to remove small factors. Its proved divisibility invariant holds for every fuel value. Composing the removals proves the exact residue-class/gcd-profile identity whenever all removed positive factors are smaller than the chosen prime. Thus the formal reduction now includes the actual stripping operation and its arbitrary-prime-size condition.

## Covering certificate soundness

`FiniteCoverCertificates.lean` adds seven theorem proofs for an exact finite covering model. Selected profiles use distinct prime labels. Each unspent choice may cover any two uncovered sample positions. A capacity certificate supplies a threshold at least two and a nonnegative weight for each prime label. Each individual profile must satisfy the declared capacity bound. The total threshold budget plus all label weights must be smaller than the uncovered sample.

Binary inclusion/exclusion branches choose an explicit profile. The inclusion branch deletes that profile's positions, reduces the budget by one, and removes all profiles with its label. The exclusion branch removes only that profile. The soundness theorem reduces every certificate to these two rules. Choosing a threshold equal to the kth-largest label capacity reproduces the existing numerical capacity cut. The proof rules require no assumption about sorting or the search heuristic.

These seven additional native audits are pending. Concrete certificate generation and kernel evaluation remain in progress.

## Concrete nine-choice certificate

The actual generator produced 4,297 nodes for all 255 sample shifts and all 5,148 profiles. There are 2,148 binary branches and 2,149 capacity leaves. A separate traversal replayed every node against the two formal proof rules, checked every live profile capacity, recomputed every label-weight sum, checked every inclusion/exclusion state transition, and rejected reused or unreachable nodes. All checks passed in V8. Generation and replay took 34171 milliseconds together.

The search uses the original profile generator and an explicit global tie order. The resulting search count can differ from the older verifier's stable inherited tie order. The certificate is in `ten-factor-certificate.json`, its exact finite profiles are in `ten-factor-profiles.json`, and the runnable generator is `generate-cover-certificate.cjs`. The original profile verifier now exports its existing functions while retaining its standalone verification entry point.

The concrete certificate and its general soundness proofs still require native Lean compilation and kernel evaluation. Their numerical proof-rule replay is recorded in `ten-factor-certificate-receipt.json`.

The capacity framework now also proves the bound from a finite support for nonzero label weights. The concrete certificate uses at most eight such weights at any leaf. This avoids repeatedly enumerating every live label during kernel checking. Nine covering-framework audits and eleven gcd/stripping audits await native compilation. The covering module uses focused Mathlib imports.
