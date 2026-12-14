# Exact numeric suffix identities — session b3e8

This package checks a source-size transformation of the original 922 natural-number certificates. It proves only that 25 pure Nat suffix functions reproduce each original value and that the resulting 24 lists equal the original lists. It supplies no concrete search-row closures and no complete H3 proof.

## Mathematical transformation

For a repeated instruction suffix of k bits, write an original certificate as n = 128 (h * 2^k + s) + r, where 0 <= r < 128 and 0 <= s < 2^k. Store a = 128 h + r. The corresponding decoder is

    c(a) = (a / 128) * 2^(k+7) + 128*s + a % 128.

Both constants are hexadecimal Nat literals. The decoder uses only Nat division, multiplication, addition, and remainder. There are no strings, macros, native proof shortcuts, changed certificate values, or changed table partitions.

The measured expression-and-definition source saving is 11,298 bytes: 169,924 original literal bytes versus 158,626 factored expression and definition bytes. This measurement is separate from audit-only modules and does not certify that a complete assembled submission meets its final byte or resource limit.

## Exact inputs

The manifest binds five source files by byte count, SHA256, and Git blob. PureNumericDefault.lean is the unchanged 350,975-byte numerical core with SHA256 a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c and Git blob 900aa63f3c5c4f730f6bd0cf57e7bcab624fd965.

The four generated source files were recovered byte-for-byte at commit 4c95eaa18025c366cf7877125c3015dd4c8171d7 under draft-v1. NumericSuffixB3e8.lean, NumericSuffixContractsB3e8.lean, and NumericSuffixTablesB3e8.lean remain unchanged.

The audit-only v2 of NumericSuffixTableContractsB3e8.lean differed only in its diagnostic tail: it prints the axioms of all 24 table equality theorems rather than only two endpoint theorems. That v2 SHA256 is ee2aba1e0788fabd89ace3be3a6d40265af316d035a0622889cb4ca98f7cebb3, Git blob ee6f68a00c92a63a2c5c12321dddb0dcb9fd16ba, and size 37,960 bytes. The previous 36,386-byte version remains in draft-v1 with SHA256 ed5d4c94d1e8eaceba42bd42fc112cdbf47e0b4e5a9cde5dcc55922e9ce4f8a4. All declaration and proof bytes in v2 were unchanged.

## Acceptance gates

1. Bind the workflow, driver, manifest, and five sources to the exact triggering Git commit. Reject missing, extra, modified, or symbolic-link source files.
2. Independently parse all 25 decoder functions and verify their power-of-two and suffix bounds. Parse the unchanged original tables, all 922 factored expressions, all 922 scalar theorem statements, and all 24 table proofs. Require exact integer values, names, order, lengths, and contiguous coverage of scalar proofs.
3. Generate 922 explicit Lean scalar type examples and 24 exact table type examples. These use original values independently parsed from PureNumericDefault.lean. Bind the resulting 414,416-byte type guard by SHA256 87d19d87cbc55e4aec4882d89df062f7d71c50dd8e86e72fea60db20ee336f96.
4. Download the official Lean 4.33.1 Linux archive, require its exact 570,405,234-byte size and SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235, and check compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
5. Freshly compile the original core, all four numerical modules, and the generated type guard. Every compiler command uses -j1 -DElab.async=false -DwarningAsError=true -M3500 --json. Each command has an actual 600-second deadline.
6. Independently replay every fresh module with leanchecker. Require a successful exit and its named replay marker, unchanged object bytes, and no standard-error output.
7. Match compiler information messages to each exact source position and fully qualified axiom-audit name. Both the table-contract module and the type guard must report all 24 table theorems. Their proof dependencies cover every scalar contract from r0 through r921. Only propext, Classical.choice, and Quot.sound are permitted.

EXACT_NUMERIC_VALUES_VERIFIED is written only after every required command and audit succeeds. Source arithmetic review alone does not produce that status. Every timeout, nonzero exit, malformed or missing audit, changed source, and missing object fails closed.

## Evidence and current status

Raw standard output/error, actual child exits, explicit harness-timeout flags, elapsed and child CPU times, source/object hashes, generated type guards, and all failure receipts are retained. Maximum RSS reported by resource.getrusage is explicitly labeled cumulative across the current driver process; it is not presented as a per-command peak.

The finalizer emits one bounded H3_SUFFIX_EVIDENCE_JSON marker containing exact text receipts and the generated type guard for retrieval through authenticated GitHub job logs. It includes no binaries, token values, or environment dump. If the payload exceeds 1,000,000 bytes, it reports that transport limit and leaves the full artifact available. Evidence transport never changes the proof status.

The workflow runs only for this branch and the exact owned workflow, driver, manifest, or five source paths. It does not trigger on SWARM_STATE.md or other sessions' files. It uses read-only repository permissions, immutable checkout/upload action pins, and no Mathlib installation.

At package preparation time, the original core and the decoder definitions had previously compiled locally, but the 922-contract local attempt stopped at a 60-second harness deadline during startup contention. The scalar and table contracts had not been accepted by Lean, and no kernel replay of this numerical package had completed. The hosted workflow must establish its own fresh result; those prior observations are not acceptance evidence.

## First hosted result and precise repair

Run 49232651405 at source commit 402318ea2a3236360ca239ac537ea21e3f56de42 freshly compiled and independently replayed PureNumericDefault, the decoder definitions, all 922 scalar contracts, and the factored table definitions. The scalar module took 1.718 seconds to compile and 0.315 seconds to replay.

The run then failed with 24 instances of “Unknown identifier congrArg2” in the table-contract module. That Mathlib convenience name is absent from the pinned Init environment. The exit was 1, with no timeout. The run did not accept the table identities or the final type guard; its complete source, raw errors, and text receipts remain available under results/run-49232651405.

Version 3 adds exactly 178 bytes: a private binary congruence theorem proved by two equality eliminations followed by reflexivity. It changes no public equality statement, scalar proof, table value, or final hypothesis. Its table-contract source has SHA256 cc37e07f028aa02cc1dc1735a26501c2ae35c7fa1eba8d6c47f3ac0c89266ae5, Git blob bf965ab7ccd50c778b2c2313d38abf379a219a7f, and size 38,138 bytes. The source gate now explicitly requires that exact helper and exactly one private theorem. All other acceptance requirements remain in force.

The portable regenerate.py embeds the original 25 decoder constants, reads the pinned original core, and reproduces the four numerical modules including this helper and all 24 axiom audits. It requires every expected output hash and refuses to overwrite differing sources. Regeneration itself does not assert Lean acceptance.
