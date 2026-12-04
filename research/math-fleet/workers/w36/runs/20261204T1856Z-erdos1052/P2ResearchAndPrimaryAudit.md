# Single repeated square: scope correction and primary-source audit

Date: 2026-12-04. Worker w36. Author of this audit: fleet_audit subagent.

**Status:** the root conjecture remains unproved. The newly located classification is Mason Hargrave's published work. This audit has inspected its source and checked a small computational pilot; it has not independently rebuilt the full classification. No mathematical novelty or completed upstream target is claimed here.

## 1. What the focused ordinary analysis established

Continue the setting of `GlobalResearchRound2.md`: the only repeated odd component is \(p^2\), \(p\ge10000\), \(a\ge10\), \(4\mid a\), and the sparse-residue argument makes \(p\equiv2\pmod3\) a divisor of the seed \(2^a+1\). The prime 3 is simple, and there is exactly one simple prime \(q\equiv2\pmod3\).

The proposed cases \(q=5\) and \(q=11\) are already covered by an accepted descendant. In
`reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean`,
`two_adic_le_nine_of_no_five_chain` proves for every admissible exceptional set that \(a\le9\) unless 5 and 7 divide the number and 5 has a simple supplier outside that set. Its `case_parent11` eliminates the 11 case by explicit supplier-chain bounds. This is stronger than our earlier finite list \(q<10000\): the surviving case is \(q=5\).

For either \(q=5\) or \(q=11\), neither prime divides \(2^a+1\) when \(4\mid a\). Apart from \(p\) and \(q\), all odd prime factors of the number are 1 modulo 3; the seed is 2 modulo 3. Therefore

\[
(-1)^{v_p(2^a+1)}=-1.
\]

The seed valuation lies in \(\{1,2\}\), so it is exactly 1. Thus the valuation-two tree pattern is impossible in these two cases. The remaining valuation of \(p\) comes from one odd donor, and every positive valuation edge has weight one. This is the one-cycle supplier pattern from the previous note.

The same source's two immediate children already narrow the 5 case substantially:

| Accepted source suffix after `Erdos1052.erdos_1052.` | Necessary bottom data when \(a>9\) |
|---|---|
| `R1.H2.R1.H2.R1.H1.R1` | If 19 divides the number: 3, 5, 7, 19, 31 are simple, and at least one of 223, 433, 607 occurs; additional exclusions and binary congruences are proved. |
| `R1.H2.R1.H2.R1.H2.R1` | If 19 does not divide the number: 3, 5, 7, 13, 79 are simple, and 631 or 1663 occurs; additional exclusions and binary congruences are proved. |

All these statements were read in the catalog snapshot `63f27075cfded77d0dadcdac59b3e8782c48f667`. The deeper descendants should be reused, not presented as new consequences.

The root agent's seed-free forced-closure identity is likewise already formalized in
`R2.H2.R1.H2.R3.lean`, theorem `forced_closure_strip`. Its descendant `H2.R3` adds exact multiplicative-order/LTE restrictions, permanent seed cofactor closure, and a Graham ceiling. The ordinary identity is sound, but its implementation would duplicate existing foundations.

## 2. The new primary release supersedes the exploratory square route

Primary source: Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd part*, snapshot v6, record [24734755](https://zenodo.org/records/24734755), uploaded 2026-12-02. The concept DOI is [10.5281/zenodo.24709184](https://doi.org/10.5281/zenodo.24709184). The public metadata licenses the material under **CC-BY-4.0** and identifies the creator as Mason Hargrave, ORCID `0000-0003-2004-2761`.

The December 1 v5 release required computed hypotheses for the square case. The December 2 v6 source discharges them and states the square and square-or-cube classifications without extra hypotheses. This distinction is essential: a secondary report describing v5 is stale for v6.

The primary paper's method removes the simple-prime chains feeding the repeated part, leaving a closed squarefree configuration. A certified uniform gap below abundance 2 for those configurations, together with a bound on the removed chains, bounds the size of a single repeated prime. The source then reduces its large-prime range to two explicit Fermat cases. This is the substantive quantitative mechanism our exploratory argument lacked. Its full local verification is pending.

### Exact predicates and conclusions

`ThmA.IsUnitaryPerfect` has exactly the same two definition bodies as upstream `Erdos1052.IsUnitaryPerfect`, modulo namespace and whitespace: the same filtered proper unitary divisors, the same divisor sum equality, and the same positivity condition. `source-audit.json` records the comparison.

`P2.ShapeP2 n` permits either an odd squarefree part, or a representation

\[
n=2^a z^2m
\]

with \(z\) an odd prime, \(m\) odd and squarefree, and \(z\nmid m\). Hence its second branch has exactly one repeated odd prime, of exponent exactly two.

The final theorem `Row6.theoremP2_unconditional` takes only a natural number, this unitary-perfect predicate, and this shape predicate, and concludes membership in \(\{6,60,90,87360\}\). `Row6.theoremP23_unconditional` additionally allows a single odd prime cube. Their proofs supply the formerly conditional binary-exponent bounds using certificate theorems.

The smaller cube-only endpoint is exact and separate:

```lean
theorem Row6.theoremP3_unconditional {z : ℕ}
    (hz : z.Prime) (hz2 : z ≠ 2) : P2.NoUPN z 3
```

Here `P2.NoUPN z e` is exactly
`∀ n a m : ℕ, IsUnitaryPerfect n → n = 2 ^ a * z ^ e * m → Odd m → Squarefree m → ¬ z ∣ m → False`.
It excludes one repeated odd prime of exponent exactly three, with all other odd prime exponents one. It gives no exclusion for an arbitrary repeated exponent or for two repeated odd primes. The source is `Row6Main.lean`, SHA256 `e7f1b618dcbb10cc3c7c41171439def8484f5fd1f4a4409be3ee0d3198bbe015`; its proof is `ThmC.theoremP3W abound_3_3 hz hz2`.

The large-prime statement `ThmC.z_cases` takes only unitary perfection, `Peel.Kp n = {z}`, and \(z\ge1269\). It concludes either

\[
z=65537,\quad v_2(v_2(n))=4,
\]

or

\[
z=167772161,\quad v_2(v_2(n))=23.
\]

`ThmC.large_sq'` combines that result with the author's explicit collision certificates to exclude every repeated square \(z^2\) with \(z\ge1269\). It does **not** use the two `PhantomFree` hypotheses. Those hypotheses remain in the broader `ThmC.theoremC` for arbitrary repeated exponent. Confusing the two theorem signatures would misstate the status.

### Source identity and toolchain

The public archive metadata and downloaded bytes agree:

- Archive: `erdos1052-v6.zip`, 31,330,505 bytes.
- MD5: `ba167e3a7842dff30c00317a25669a14`.
- SHA256: `2be3a82e92a8400b17bae8920a741c6c091601078104708dff36ee02428fa4d5`.
- `P2Unconditional.lean`: SHA256 `8b1635747981211b86e38005762e3a75738d056fdadc14f0f270e99d4f6d6b6c`.
- `ThmCP2.lean`: SHA256 `0e1e3bd36130285770996bb4fe5955ba22b0df45abe652b75427626916571ede`.
- `ThmCMain.lean`: SHA256 `a1cffce4b5a40e0f4779e1cdc727af14369f4479a7408cc0cf9afd25d110ca96`.
- `P2.lean`: SHA256 `a86ec2191545dc5850f4d632fcd5a9ef9863f053c27a54a954e8db262aa3f37c`.

The author's cloud-build report pins Lean `leanprover/lean4:v4.33.1` and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, matching this worker's environment. That repository commit fixes the Mathlib dependency used by the environment.

The complete local import closure for `P2Unconditional` is 64 Lean modules totaling 5,420,420 source bytes. Its external imports are Mathlib modules only. A comment-aware scan found no `sorry`, `admit`, custom axiom declarations, `native_decide`, `unsafe`, `implemented_by`, `skipKernelTC`, or `trustLevel` tokens in these sources. This is source inspection, not a replacement for a kernel build.

The selected immutable sources and authors' logs are under
`audit/hargrave/source/lean/`; the full hash manifest is
`audit/hargrave/P2Unconditional.dependencies.json`.
The downloaded zip was removed after extraction to recover disk space; its URL, size, hashes, and deletion rationale are retained in `archive-provenance.json`. No selected source bytes were changed.

## 3. Rebuilding within the executor's resource limits

| Target | Local source modules | Source bytes | Author-reported limiting compilation |
|---|---:|---:|---|
| `ThmCMain` | 27 | 271,740 | `ThmCSearch14`: about 13 minutes and 11.5 GB RSS. |
| `ThmCP2` | 33 | 370,339 | Same modular-search prerequisite. |
| `Row6Main` (cube-only endpoint) | 33 | 400,604 | Broad Mathlib imports; the cube gap certificate itself has only 487 nodes. No `ThmCSearch14/16` or `Row6Cert52/112/1812` imports. |
| `P2Unconditional` | 64 | 5,420,420 | `Row6Cert52`: about 2 h 42 min and 546 GB RSS. |

The executor has less memory than those original peak figures. No such full build was launched. Two source-preserving proof-engineering routes are available:

1. **Modular search.** `ThmCSearch14` and `ThmCSearch16` are finite Boolean computations over arithmetic progressions, with existing proved concatenation lemmas `noHitR_add` and `combine`. Their current chunks contain 97,979 and 61,237 candidates. Splitting into about 1,000 candidates per separately compiled proof keeps the arithmetic and final theorem unchanged.
2. **The \(5^2\) certificate.** `Row6Cert52` reduces an entire large certificate at once. Generate a correctness lemma for each small subtree at its exact incoming checker state, then assemble by the equations of the existing `Row6.check`. Each final theorem must reference checked child lemmas, not re-evaluate the entire certificate. The existing soundness theorem and mathematical statement can remain unchanged.

### Current v6 data shards versus proof checking

The current release already contains **22 data shards**, `lean/Row6Cert52_a.lean` through `lean/Row6Cert52_v.lean`. These define the certificate constructors. They do not prove checks for each subtree. The current top-level `lean/Row6Cert52.lean` (SHA256 `3bce028cffcfa20be0fdb88f9f2faa0e8345a902a117ed9dc314fb6666d51986`) imports `Row6Cert52_v`, defines `cert_c5e2 := (.A 3 [] c5e2_s858)`, and still proves the entire `run Pc5e2 cert_c5e2 = true` by one `decide +kernel`.

Thus the reported large memory cost already includes the existing data sharding. This is stated in the current v6 `STATEMENT.md` (Changes from version 5), in `lean/README.txt` next to the 22-shard description, and in `lean/cloud-build/REPORT.md`. The archived `lean/Row6Cert52.out` records a run starting `2026-12-01T20:30:59Z`, ending `2026-12-01T23:12:52Z`, with exit status zero, elapsed `2:41:52`, and maximum resident set size `572834832` kB. Each individual data-shard build used about 0.6–1.2 GB. The proposed resource improvement therefore concerns *separately checked proof lemmas*, in addition to the existing data modules.

The selected source paths are archive-root `lean/...` paths. `audit/hargrave/Row6Cert52.provenance-reconciliation.json` records a second hash-verified in-memory download, exact path occurrence counts, all matching basenames, and byte-for-byte comparison with the extracted files. No copy of the re-downloaded archive is retained on disk.

### Measured modular pilot

`SearchChunkPilot.lean` uses the author's recurrence and checks only the first and last 1,000 candidates of the \(t=14\) interval. It passed independently with:

```
lean -j1 -M2048 -DwarningAsError=true -DmaxHeartbeats=0 SearchChunkPilot.lean
```

Elapsed time was 3.698 seconds; peak child RSS was 626,676 kB. Both axiom reports were empty. The source SHA256 is `9ba75660fc4834514bec6792c0ff37d79e8b4ec80df6af5b07b0c0e641099412`; the complete receipt is `audit/hargrave/SearchChunkPilot.receipt.json`.

An initial operating-system virtual-address cap failed during Lean runtime initialization. Lean's documented `-M2048` memory option succeeded. The unsuccessful attempts are retained in the receipt. The pilot verifies **two intervals only**, not the complete modular search, `z_cases`, or P2.

### Certificate structure measured without executing proof guards

The source parser `audit/hargrave/inspect_certificate.py` follows the published tree's exact state transitions. It reports:

- 265,010 constructors: 143,413 advance nodes, 60,798 branch nodes, 57,779 tail leaves, 3,013 abundance leaves, and 7 obstruction leaves.
- 859 named subtrees, each referenced exactly once.
- At most 9 active roots, hence at most 512 subsets in each candidate guard.
- The largest sampled arithmetic states have fewer than 500 bits.

These measurements support bounded subtree checking; they do not prove any guard. Full metrics and source hashes are retained in `Row6Cert52.resource-analysis.json`.

## 4. Completion criteria for an attributed port

Before publication, the parent must finish exact-target ownership checks, choose the minimal required source subset, build every required theorem locally with safe proof chunks or already accepted prerequisites, and check the final theorem against the exact upstream target. Keep Hargrave's attribution and CC-BY-4.0 provenance. Imported claims and author-supplied build logs must remain distinguished from the worker's own checker receipts until that build succeeds.

The present milestone is a verified primary-source discovery, a source and dependency audit, and a locally checked resource pilot. It neither resolves Erdős 1052 nor completes the proposed descendant.
