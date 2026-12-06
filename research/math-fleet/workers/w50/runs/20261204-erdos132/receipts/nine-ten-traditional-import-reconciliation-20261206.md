# Nine/ten consumer failure: ordinary import closure

The repaired run 47632587905, job 146028299199, restored all thirteen ZIPs and
accepted RetainedSixPublicClassification, RetainedSixPublicIsolated and
RetainedRootAssembly. NineTenComplete then failed at import, not in a theorem
body: missing ProjectionR5359.olean. It has not established the unconditional
statement.

The original retained slot (15948875444, 57,765,313 bytes, producer 47552660709)
is a modular/public closure, not sufficient for the ordinary final import.
There is an already successful provider for the full ordinary closure:

- run 47557699978, job 145861327954 (traditional), source
  385499fdce772ede8df7d08b1eae1c8d809a4dc8;
- artifact 15967884657, name w50-git-111-traditional-and-modular;
- ZIP SHA-256 e4bb9ce4fc1a7df07d7e03a7aa637c19a0f5931c318299d65d5aa4425f8b5aed;
- 310,277,832 bytes; all twelve private rebuilds and traditional job successful;
- producer transcript: 1,955 replayed private modules, 7,893 archived object
  facets, ordinary GitTraditionalRetained.checked accepted with allowed axioms.

The worker already has certificates/restore_traditional_retained_slot.py at
f083bd572b61ca420093f65d7028baed48485866. Its install routine checks the ZIP
digest, exact public source hashes, all private grade and source bindings,
all 111 ProjectionR*.olean objects, and the ordinary probe. However, the
current assemble_nine_ten.py recognizes only the original or older generic
retained slot names, and does not invoke this strict traditional installer.

Recommended foreground repair: recognize the traditional bundle as an
alternative provider of the same retained slot, keeping both older formats;
check artifact name, digest, successful immutable producer and byte size
against API metadata, then invoke the existing strict installer before
adding its imports directory to LEAN_PATH. Use the 13-slot release with the
traditional record replacing the original retained record, preserving its
original provenance in receipts (no additional required slot and no
unverified manifest). Run the same final Lean consumer and check exact
theorem types and permitted dependencies. No fresh artifact production is
necessary unless the pinned traditional archive fails its byte checks.

The logs included here are the actual completed failed consumer and
successful traditional producer. Metadata was read from GitHub; the helper
did not download the 310 MB ZIP, edit the owner's branch, modify the manifest,
or launch a duplicate consumer. This is scoped evidence for foreground
integration. The two unrestricted root assertions remain open.
