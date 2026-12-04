# Checkpoint 04 — two new direct exclusions and complete q7841 candidate

Status IN_PROGRESS. Exact target is not complete, officially checked, submitted or merged.

## New fully kernel-verified direct cases

Hosted ECM run 47408989456 found:
- q=7561, M cofactor, sigma=1000009: r=62316484753152755110085801.
- q=7817, L cofactor, sigma=1000002: r=12173340216125135607557957.

Both divide 2^(2q)+1, are 2 modulo 3 and are nonzero modulo 5. The exact target already assumes that such a witness excludes q from the exponent. Primality is not required.

DirectWitnesses.lean proves both numerical conjunctions and both implications from the exact target hx hypothesis. Lean4.33.1 (compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6) accepted the file with exit0. All four theorem axiom reports are empty. Complete local checker commands, environment, elapsed time, source hash, stdout and stderr are committed. Independent Python checks agree. The source SHA256 is1ef312cc6fb44f90499b575fafef7adc7bc9495d64002b0e7a5a835a4e704d54.

The six prior balance-equation exclusions remain verified by hosted run47408180310. There are now eight formally verified case exclusions, using the exact assumptions needed by the target.

## q7841 complete candidate

Chain7841.lean contains65 declarations and350978bytes, including the two bound refinements, three generic finite-condition lemmas, all55 finite-tree nodes, the forced initial chain and exact balance/n-level wrappers. SHA25687b636d09be2f941e749bd94768ebf783cfc4b2905e881755301503b91283c31. It contains no placeholders; it has not yet been accepted by Lean.

Two independent mathematical audits cover the full tree and all23362 finite-predicate cases. These are mathematical preparation receipts, not compiler acceptance. The separate hosted q7841 profile checks both exact public theorem signatures and all65 transitive-axiom reports. The four isolated bound lemmas are already compiling in run47411961162, while the six existing helpers are rechecked in47411960778 after the shared-driver refactor.

## Exact target integration

Target.lean now has two sorry placeholders, for7321 and9497. The q7841 case references the unverified complete candidate; it must not be counted as accepted before its hosted run succeeds. The target is386517bytes with89 declarations, below the524288-byte submission limit.

The assembly script preserves frozen proof bodies, scopes formerly global resource settings around individual theorems as required by the canonical linter, and retains the exact original import and OMA.solution signature. Before the two direct additions, canonical lint accepted the target identity and all formatting rules and rejected only the remaining sorry. Full compilation/official checking remains pending completion of every case.

## Search and operational state

All new factoring is focused on7321 and9497. Existing completed7561/7817 receipts are retained, and no further curves are scheduled for them. Negative search results remain explicitly bounded. Interrupted writes caused by shared scratch exhaustion are not recorded as completed negative curves.

To recover writable space, only three reproducible Git-history pack files in this worker's unused local Mathlib dependency cache were removed. All Lean source files and the core Lean compiler were retained. Exact paths/pin are recorded. Full Mathlib proofs continue to compile in immutable hosted environments; this local dependency checkout is not a usable full build until its object cache is restored.

No other worker claims or branches were modified.
