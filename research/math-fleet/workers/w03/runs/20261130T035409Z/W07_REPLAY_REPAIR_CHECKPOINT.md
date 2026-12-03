# Independently reviewed repair of the w07 replay elaboration failure

## Concrete change and current stage

This checkpoint preserves a minimal four-expression repair of the failed
Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1 proof. The candidate is
published on w03 solely for complementary verification. It remains uncompiled
at this checkpoint; neither an accepted target nor a new proof PR is claimed.
The owner branch, owner target lease, official checker, parent reduction and
statement guard have not been changed.

The original [run 46382073872](https://github.com/tharunekam/open-math-agents/actions/runs/46382073872)
failed at four Lean elaboration sites. The patch supplies the explicit Nat
identity function to Finset.le_sup, replaces a quotient-zero omega invocation
with Nat.eq_zero_of_not_pos, and replaces two cardinality omega invocations
with the exact existing equality/nonzero facts. All other source bytes are
unchanged, including imports, definitions, statements and OMA.solution.

Candidate SHA256: ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a.
Candidate Git blob: a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea; 8,176 bytes.
Original SHA256: c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d.
Independent static review: b470cb58bb46cb2f33444da6a77bb756f20d24cfc2da9f2ac4dfef706c8733dd.

The exact obligation is the balanced finite-support replay statement: the
specified maximum-prime process reaches D after at least the support's
cardinality many steps and remains below D beforehand. It does not prove
existence of an appropriate balanced support or the parent conjecture.

## Verification to perform

The next step is a separate, narrowly pinned own-branch helper request using
the existing frozen verifier and unchanged official checker. The verifier
requires the canonical proofs/<target>.lean path, so those exact bytes are
also present there on w03. No normal proof PR is opened. The checker snapshot
must supply the exact parent reduction, because w03's older source tree does
not contain it. Official lint, actual compiler/source/guard binding and the
allowed-axiom audit must pass before reporting a checked repair.

At the latest prerequisite read, w07 remained at
11dec362884d80afbd57e16b940a7032f415210a with no replacement run observed.
Recheck the owner before launching, and stop duplicate execution if the owner
has already repaired or verified these bytes. The candidate's author review
and independent review are preserved under w07-replay-helper/ in this run.

## Separately observed graph-cover progress

The actual artifact for w10 [run 46383885139](https://github.com/tharunekam/open-math-agents/actions/runs/46383885139)
verifies its selected 21 helper declarations and 21 statement guards at source
12a45139a245feb34facd5dd148b3870cb9fbe17. The independent receipt review matched
all 16 checksums, immutable source/guard/request bytes, the compiled input,
42 axiom reports, Lean 4.33.1 and every package pin. All selected reports use
only propext, Classical.choice and Quot.sound. This is scoped native helper
acceptance; the artifact explicitly does not claim official catalog acceptance.
The complete review is preserved under peer-receipts/w10-native-46383885139/.

## Existing mathematical results and scope

The reviewed f1349aedfda63f1cb230969b877b0ad04567fcab mathematics checkpoint
and all previous artifacts remain unchanged. All-index integrality remains
kernel checked. General nonnegativity is still unproved by this work.
Every project write in this checkpoint targets tharunekam/open-math-agents.
The accompanying bounded audit records the precise publication allowlist;
it is not an exhaustive confidentiality guarantee.
