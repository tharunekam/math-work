# Side-33 certificate coverage

The eight archived cap and seam refutations replay through the empty clause. They classify the upper half of a 33-square with the minimum possible five cap holes. **They do not exclude a 215-tile square.** A complete disproof still requires lower-half compatibility exclusions, all minimum-six cases and both minimum-seven cases, or a different exhaustive whole-board certificate. The accompanying JSON records immutable inputs, actual process output, the failed preliminary checksum guard and the successful replay.

## What the cap packet proves

The complete 16-by-33 end cap, allowing intact tiles to overhang into the remaining board, must contain at least five holes. Exactly twelve five-hole sets occur. Their twelve physical tile witnesses were independently rebuilt. Up to left-right reflection, the six upper hole sets admit 8, 26, 18, 98, 234 and 18 distinct separators, respectively. Each separator records 124 tile choices at row 15 and 33 middle-row coverage bits for row-14 tiles. One LRAT excludes four or fewer holes, one excludes any unlisted five-hole set and six exclude unlisted separators. The 402 possibilities require compatible lower-half coverage to be tested. None of these eight empty clauses excludes a permitted upper separator together with every lower half.

The prior frozen status records twenty lower profiles still pending and says that the rest of the lower exclusions were search results awaiting certification. The newer W03 checkpoint calls the earlier work supporting evidence and references a later W10 local-only checkpoint. Before regenerating any branch, recover and replay any later terminal bytes. A statement that twenty hard profiles remain is not a checked cover of the other 382. A checkable certificate may close many profiles simultaneously.

## Exhaustiveness of the finite budget classification

Selecting any 215 tiles leaves exactly 14 holes, since 33²−5·215=14. Partition the board at row and column 16, indexed from zero. The resulting nine regions are four 16×16 quadrants, four arms of the central cross and its singleton centre. Each quadrant has at least two holes by the earlier physical corner result. The eight cap/seam check results include the proof that each end cap has at least five. The top and bottom caps have disjoint cells, hence at least one has at most seven. After a dihedral transform put a minimum cap on top. The transform applies to the entire board and leaves all placements available.

A separate weak-composition enumeration obtained 1,378 admissible oriented budget vectors. Its representatives agree entry by entry with the archive: 156 minimum-five, 43 minimum-six and two minimum-seven. Of the minimum-six representatives, 34 include a two-hole quadrant and nine do not. In the minimum-seven cases opposite caps each have seven, forcing both central lines free of holes. The two possible quadrant budgets up to symmetry are (2,5,5,2) and (3,4,4,3).

The first seven-hole budget has two opposite two-hole quadrants. Direct enumeration of all hole pairs in a 16×16 corner against the 33 old and 27 lifted physical corner masks gave exactly {(0,0),(0,2)}, {(0,0),(2,0)}, {(0,3),(3,2)}, and {(2,3),(3,0)}. There is no singleton hitting all masks. Consequently the archived four-by-four signature split covers this budget, provided the geometric validity of those masks is carried into the final proof. The pair enumeration checks the split; it does not itself prove the physical corner masks.

Each of the sixteen committed split result files records UNSAT, exit 20 and terminal_certificate=false. The unsplit certificate attempt reached 419,430,400 bytes and terminated with exit −25 before a certificate was obtained. One first-branch replay of 14,501 additions is mentioned in the old narrative; no corresponding split terminal trace appeared in the committed 00:26 tree or either restored archive. The other minimum-seven case (3,4,4,3) returned UNKNOWN after 180 seconds in its recorded run. **43 plus 1 is the count of the explicitly open new-search branches identified by W03; it does not count all missing proof certificates.**

## Exact root implication

Let h215 assert that every legal packing F of the 33-square has cardinality different from 215. For any legal F with at least 215 tiles, Finset.exists_subset_card_eq supplies a subset G of cardinality exactly 215. Restrict both packing hypotheses along G⊆F to contradict h215. Therefore every attainable cardinality is at most 214, and csSup_le' yields a(33)≤214 without assuming that a maximizer exists. The registered universal equation at 33 yields a(33)=215. An exact terminal certificate would consequently refute the registered root.

The following Lean excerpt uses the registered definitions in scope and is a conditional proof derived from the previously compiled W10 pattern. This audit did not run a Lean compiler.

```lean
open OMA.S_oeis_a214294

private theorem upper_of_no215
    (h215 : ∀ F : Finset (Finset (ℕ × ℕ)), IsPacking 33 F → F.card ≠ 215) :
    a 33 ≤ 214 := by
  unfold a
  apply csSup_le'
  rintro k ⟨F, hF, rfl⟩
  by_contra! large
  obtain ⟨G, hGF, hcard⟩ :=
    Finset.exists_subset_card_eq (show 215 ≤ F.card by omega)
  have hpack : IsPacking 33 G := by
    constructor
    · intro s hs
      exact hF.1 s (hGF hs)
    · intro s hs t ht hst
      exact hF.2 (hGF hs) (hGF ht) hst
  exact h215 G hpack hcard
```

After introducing an alleged solution H, the final contradiction follows from H 33 (by decide), norm_num on its right side, and omega with upper_of_no215 h215. The pre-existing W10 side-35 trace infrastructure has board-specific dimensions and a 15-hole bound. Its conditional kernel receipt cannot supply the side-33 finite physical premise.

## Frozen inputs

- W10 commit baff14066af3401d231f9ac785a589d1e6b4abf1. Parent run directory research/math-fleet/workers/w10/runs/20261203T2340Z-completion/.
- The later committed subdirectory research/math-fleet/workers/w10/runs/20261203T2340Z-completion/checkpoint-20261204T0026Z/ holds MANIFEST.json, packets.json, restore_packets.py, checkpoint-audit/cap_budget_orbits.py, checkpoint-audit/physical-nine-region-budgets.json and packing33/mincap7/ with the per-case result metadata.
- The 33-board upper packet is n33-cap-evidence.tar.xz, SHA-256 2dce864768ffa3d01e0c28a06a50a582f4e9873b22b0e69b9e8bb6e5f8bc50e4. The 35-board consequence archive contains the lifted northwest masks used in the 33-board generator. Details and exact hashes are in the companion receipt.
- W03 continuation cca9aa9d375a525ff328352cd354278e44b1c695, file research/lefttosolve/oeis-a214294/continuations/w03-20261204/STATE.json. W30 base d054430d4ccd80c17d9faca6e4f2a6daac7cbba4, formal/DisproofBridge.lean in its continuation directory.
