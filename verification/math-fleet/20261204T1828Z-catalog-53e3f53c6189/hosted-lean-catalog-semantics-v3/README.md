# Northwest catalog semantics: hosted revision 3

This packet prepares **31 Lean modules and 221 distinct theorem reports** for a pinned hosted check. The inventory comprises 115 previously accepted baseline declarations and 106 declarations in the catalog helper modules. Static validation checks the exact source bytes, imports, declaration inventory, runner contract, and shell/workflow syntax. It does not establish Lean acceptance.

## Changes in this revision

The saved counter equality rewrites array mapping to list mapping before kernel reduction. The blocker proof traverses its two saved tables linearly in four groups. A generic proof of the row-major region enumeration supplies the literal-set semantics of dense two-hole clauses; each of the four long saved rows is then checked by ordered list equality. The original saved row tables and public semantics interfaces are retained.

The incidence proof and optional tile decoder use the supplied repaired sources. Incidence is compiled immediately after ConcreteCatalog35Review. Numeric model composition is compiled immediately after CornerBlockerReview, ahead of the expensive saved-table checks. A failed module blocks its dependents while independent modules continue; a partial audit never establishes whole-request success.

## Runtime and resource contract

The request preserves every runtime, canonical statement, checker-tree, and original dependency pin from revision 2, including original source commit d29d7f9d190fbd19a99c676c38194ee0cb184cfe. The hosted driver validates the exact ordered module hashes, byte counts, imports, declarations, and resource policy before compilation.

Each module has a cap of at most 240 seconds. Source compilation has an aggregate budget of 1800 seconds, followed by a reserved 180-second axiom audit. The compile container has a 2010-second shell cap, and the outer execution deadline remains 3300 seconds. The existing 6 GiB, two-CPU, read-only-input, network-disabled compile container is retained.

The workflow is .github/workflows/c3333-catalog-semantics.yml, with an exact copy in replay.yml. It reads the committed packet at the triggering Git commit. The generated independent audit names all 221 declarations.

## Evidence and remaining obligations

source-provenance.json records the immutable source origins. source-manifest.json records all 31 source identities and their order. STATIC-VALIDATION.json reports the actual preparation checks; PACKET-MANIFEST.json inventories the assembled packet. The base packet is revision 2 at commit 11d05b8c7337e60e56504abecbd3c007f1759811. The dense-blocker source manifest is immutable blob a5b2be8cd2e1ebb7d210c8a9f1749f942bdaa0e6.

At preparation time, official_checked, full_root_accepted, full_target, publication_ready, new_modules_kernel_checked, and hosted_job_started are all false. Complete physical interpretation of all 56,519 input rows, the full concrete kernel catalog refutation, and the final A214294 theorem require their own completed checks.
