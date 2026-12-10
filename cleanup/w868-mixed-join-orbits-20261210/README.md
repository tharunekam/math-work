# W868 mixed-provenance numerical join audit and catalogue orbit reduction

Scope: owner-offered support review of the numerical join driver, not an independent review of the account's registered root statement. Claim generation 1, mixed-quarter-audit-20261210t0337z. Input 28543d41d27b156c79974e2ba4efd4d70ba42424. Driver blob 2844b907c7575bb27578ef495d9b7a8439a8d86d at the successful join head d54626e780a0da43ac3f093b49b5f2edb11a2550 matches the offered input and inspected owner branch. Original worker authorship retained.

## 1. Native receipt authentication

The existing native numerical join run [48122369359](https://github.com/tharunekam/math-work/actions/runs/48122369359), job 147676124974, succeeded at d54626e780a0da43ac3f093b49b5f2edb11a2550. Compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, lean4:v4.33.1. The four quarter domains [0,3137), [3137,6875), [6875,10776), [10776,14664) partition the exact Fin 14664 domain. The branch source tests k.val < cut and passes the left upper bound or the right lower bound (omega); k.isLt supplies the domain endpoint. Both halves, the combined theorem and ordinary-import probe have actual axiom reports restricted to propext, Classical.choice and Quot.sound. The ordinary import asserts the same Result on table9 k and 28-edgeCount of that table entry.

New independent extraction of Q0, Q1 and final join ZIPs: SHA-256, ZIP CRC, original immutable log receipt inventory, all repaired source bytes, strict receipt fields, actual axiom reports and all four object companions checked. No native compiler rerun.

| item | Q0 | Q1 |
|---|---:|---:|
| ZIP entries | 2739 | 2529 |
| Original passing modules | 260 | 277 |
| Failed modules repaired | 13 | 5 |
| Blocked modules recompiled | 48 | 23 |
| Verified source/receipt pairs | 321 | 305 |
| Object companions | 1284 | 1220 |
| Actual module axiom reports | 3474 | 4059 |

626 source/receipt pairs, 2504 object checks, 7533 module axiom reports, plus two quarter ordinary-import probes and four final join receipts. The 613 unique modules include 13 shared modules with identical source and object signatures; all matched the authenticated-inputs manifest in the final join. Its manifest lists 1159 installed modules. Each repaired source differs from the original only by the prescribed synthesis-instance option additions; the original passing dependency closure was checked. Every recovered receipt contains all four expected companions (.olean, .olean.private, .olean.server, .ir).

Exact artifact pins:
- Q0 run 48044690241, job 147402683099, artifact 16162822632, SHA256 bef95adbb530e55834fc53b683413444394aff58688d4e479a1ff25874aa3e33, 192761462 bytes.
- Q1 run 48051881483, job 147427410265, artifact 16164509985, SHA256 1641de6bbeedc56cb38ca89a8940bcd726e5a10db3fe35cd8a8eef8cf8c2e87f, 201767322 bytes.
- Final join artifact 16235580736, SHA256 84aaa4071117048c7023a4f961dd35cb703e2f0a26d4cda62539b02367a8a0a9, 287002 bytes.
- Q2/Q3 run 48061938049, successful jobs 147461988146 and 147461987466, artifacts 16193418320 (d69a41d0d7034be0b2ecd6ddc0a60dcfb0e44567e15a1d197597f6be2197de6e) and 16189062678 (8034bdebf16823cacf70e6c15760887e11f57661a3d4f4ba5c07e057c8bdbb38). Bundle pins 73bc4dde8bf8bbb9e10443c597c589dab9e6b476c41d1497f3bda09e92bf9b8e and 2efbc3d0bbba603ef2f0684254eecb923d7e54e753055194f6a9b057f8e8c05e respectively. Metadata checked, these two archives were not independently re-extracted here.

Original receipt inventories: Q0 archived audit blob 5e81ae7ac6e1ef2ec673c6083f475ebb03891dcb at 55e231... and Q1 audit blob 1804e807e79f67ac817c02523de07cc8a5097abb at 3702ed... . SHA256 of sorted ASCII module + space + original receipt SHA + LF inventory, respectively d1d434ac16c60996f8399255bfc30c06d73155997d0d495aea9c587cedeb7020 and 6fc1af96c3795df4fc13f949cf93af4ea82090077002f59169cfca366ad0c1ba. Independently extracted archives matched both pinned inventory digests.

The independent auditor audit.py is Python syntax checked and replayed against all three original archives. Nine negative tests rejected unexpected axioms/declarations/duplicate or warning output, and missing/duplicate/corrupt/incorrect-length/incorrect-name companion objects. The auditor's initial assumption that every module had a separate archived prior source was corrected: only repaired failures require this source, all others must match the original manifest. This is not a rerun of the pinned producer driver; the successful hosted run establishes execution of that driver. Possible hardening for future runs: explicitly bind job attempt to the pin and require the full expected companion suffix set at installation (actual recovered objects satisfy the stronger requirement). No concrete failure of the successful join was found. No owner sources were modified.

## 2. Mathematical catalogue-completeness reduction

Let H be a finite K4-free parent on n vertices and H[S] denote its extension by one new vertex adjacent exactly to S, a subset of the parent vertices. For any automorphism a of H, a extends to an isomorphism H[S] -> H[a(S)] by fixing the new vertex. Consequently legality, 3-colourability and target catalogue representation are invariant under this action on subsets.

H[S] is K4-free iff S contains no triangle of H: any new K4 includes the new vertex, and its remaining three vertices must form a triangle in S. Thus the illegal subsets form an upward-closed family generated by the parent triangles.

H[S] is 3-colourable iff there is a proper 3-colouring f of H and a colour c not used on S. Necessity follows by restricting a proper colouring of the extension and choosing the colour of the new vertex. Sufficiency follows by assigning that colour to the new vertex. Empty colour classes are permitted. The terminal 3-colourable subsets are therefore a downward-closed family generated by the complements of colour classes over all proper parent 3-colourings. Only inclusion-maximal such subsets need explicit colouring witnesses.

For a parent whose automorphisms act on its neighbourhood masks, one may certify representative extensions in each orbit and transport using the isomorphism above. In the nonterminal advance_free step no 3-colourable parent extension can be pruned merely because it is 3-colourable: every legal orbit must be represented in the next catalogue. In the advance_terminal step the illegal and 3-colourable orbits can instead be discharged with triangle or colouring witnesses; only the legal non-3-colourable orbits need catalogue isomorphism witnesses. This gives a sound decomposition of the exact remaining coverage obligation in NineCatalogue.lean, distinct from the numerical table theorem. Burnside's lemma independently counts the subset orbits: a permutation with c cycles fixes exactly 2^c subsets (unions of cycles), and restricting these fixed subsets to each invariant terminal class gives its orbit count.

## 3. Independent exhaustive computation on the pinned Lean catalogue

Input: research/math-fleet/workers/w868/experiments/NineCatalogueData.lean at 725c9cff74c10c3a22d70677e185a0e02febcf28, blob cdd273022fb99589f885715b20191b303c2a0e71, SHA256 7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c. Pair indices agree with SevenFamilyCert.lean. Packed 21/28-bit parent masks decoded exactly, no duplicated exact masks.

| quantity | order 7 -> 8 | order 8 -> 9 |
|---|---:|---:|
| Parents | 685 | 6431 |
| All neighbourhoods | 87680 | 1646336 |
| Sum of automorphism group orders | 10750 | 82555 |
| Nontrivial automorphism parents | 567 | 4296 |
| All subset orbits | 53678 | 1175324 |
| Legal neighbourhoods | 69312 | 1180897 |
| Legal orbits | 41616 | 831359 |
| 3-colourable neighbourhoods | 65379 | 1024274 |
| 3-colourable orbits | 39067 | 711401 |
| Proper parent colour partitions | 8032 | 65153 |
| Inclusion-maximal 3-colourable masks | 2247 | 23024 |
| Residual catalogue representative obligations | 41616 | 119958 |

Exact backtracking enumerated the automorphisms using degree/neighbour-degree invariants then bijection and pair adjacency tests. Independent Burnside counts matched all subset orbits and both invariant terminal classes for every parent. Proper colour partitions were enumerated by canonical introduction of colour names. A second, direct graph-colouring backtracking method with the new vertex fixed to colour zero checked the terminal classification on all 1,229,002 orbit representatives. Direct orbit invariance checks passed. Per-parent FNV64 aggregate digests b334f4c78758e8ab and 4028b63021fd935e. Two connector computations agreed on the common quantities; second added maximal-mask and independent colouring checks. The saved Node wrapper verifies the full source SHA256 and exact expected output; its algorithm ran in the connector, not as a local Node process.

In the order-8 terminal step only 156623 raw masks survive the two terminal filters; automorphism compression leaves 119958 (23.41% fewer). This is 7.29% of the original 1646336 total transition obligations, not a claim of a 92.71% reduction in runtime or in already-filtered expensive checks. In the nonterminal order-7 step the 69312 legal masks reduce to 41616 representative obligations.

Reproduce:
- `python audit.py /path/to/downloads` (use the three archive names in the script).
- `git show 725c9cff74c10c3a22d70677e185a0e02febcf28:research/math-fleet/workers/w868/experiments/NineCatalogueData.lean > /tmp/NineCatalogueData.lean`
- `node verify.mjs /tmp/NineCatalogueData.lean`

## 4. Remaining obligations and handoff

The orbit theorem is written mathematics with exhaustive exact regression, not newly kernel-checked Lean. Implement transport and terminal monotonicity lemmas in Lean, produce/check the orbit map and terminal witnesses, bind the residual representatives to the actual target table, complete the earlier order steps, then perform the final ordinary-import graph composition. Counts alone do not certify catalogue completeness; no claim of a graph theorem or solution to the infinite root. The successful numeric join and separately verified graph bridge do not discharge the missing completeness premise.

No duplicate workflow, upstream filing or change to active owner source. Current upstream PRs 222373, 222421, 193210 are open; their five exact receiver paths were absent on canonical main when inspected. Existing W135 native replays remain successful; W842 exceptional graph replay and occupancy monotonicity remain successful; support-budget run cancelled, registered wrappers and W160 router/selector failed in the inspected historical runs. Those repairs and full signed-receipt reconciliation are separate from this scope. Public profile remains at last observed 155 proofs, 767 points, 143 reduction steps; no public root solve claimed. Pending priority endpoint inaccessible. Registry changes used guarded blob writes rather than the offline planner.
