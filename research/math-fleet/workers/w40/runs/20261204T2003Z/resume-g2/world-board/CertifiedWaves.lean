import FixedRows
import DirectedBlocks

namespace W40CertifiedWaves
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint

/-- Each board is sound for every valuation fitting one of the geometric regions. -/
abbrev Certified (rs : List Region) := {b : Board // ∀ (v : Nat → Bool) (r : Nat),
  AllFit v r 0 rs → (∀ j, modelsClause v (read j)) → Good v r b}

def start (rs : List Region) (cached : {b : Board // populate rs 0 ⟨size rs,.empty⟩ = b}) : Certified rs :=
  ⟨cached.val, by
    intro v r fits _
    rw [← cached.property]
    exact populate_good _ _ _ _ _ (W40MaskTrie.empty_good _ _) fits⟩

def run (mask : Nat) : List (Nat × Nat) → Board → Board
  | [], b => b
  | (i, d)::rest, b => run mask rest (W40FixedRows.runRow b mask d (read i))

theorem run_good (mask : Nat) (pairs : List (Nat × Nat)) (b : Board) {v : Nat → Bool} {r : Nat}
    (good : Good v r b) (rows : ∀ j, modelsClause v (read j)) : Good v r (run mask pairs b) := by
  induction pairs generalizing b with
  | nil => exact good
  | cons p rest ih =>
    rcases p with ⟨i,d⟩
    exact ih _ (W40FixedRows.runRow_good _ _ _ _ good (rows i))

def liveMask (width : Nat) := (1 <<< width) - 1

def next {rs : List Region} (old : Certified rs) (pairs : List (Nat × Nat)) (width : Nat)
    (cache : {b : Board // run (liveMask width) pairs old.val = b}) : Certified rs :=
  ⟨cache.val, by
    intro v r fits rows
    rw [← cache.property]
    exact run_good _ _ _ (old.property v r fits rows) rows⟩

theorem impossible {rs : List Region} (final : Certified rs) {width : Nat} (size_eq : size rs = width)
    (closed : conflicts final.val 1040 &&& liveMask width = liveMask width) (v : Nat → Bool)
    (rows : ∀ j, modelsClause v (read j)) (c : Region) (member : c ∈ rs) (assigned : holds v c) : False := by
  obtain ⟨r,_,bound,fits⟩ := select_world rs member assigned 0
  have clear := conflicts_clear (final.property v r fits rows) 1040
  have below : r < width := by omega
  have bit := congrArg (fun m : Nat => m.testBit r) closed
  simp [liveMask,Nat.one_shiftLeft,clear,below] at bit

theorem geometric {i width : Nat} (low : i < 1899) (audited : Audited) (final : Certified members)
    (size_eq : size members = width) (closed : conflicts final.val 1040 &&& liveMask width = liveMask width)
    {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  apply impossible (rs := members) final size_eq closed _ (tableModels audited pk hn (W40Rules.fixedUnits_hold x y z w)) (regionAt i)
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  · exact compatible (treeAt i) hp hq
end W40CertifiedWaves
#print axioms W40CertifiedWaves.geometric
