import GlobalInitial
import TrieFastSweep

namespace W40WaveTape
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint

abbrev State (rs : List Region) := {b : Board // ∀ (v : Nat → Bool) (r : Nat),
  AllFit v r 0 rs → (∀ j, modelsClause v (read j)) → Good v r b}

set_option maxRecDepth 16384 in
def initial : State members := ⟨W40TrieGlobalInitial.normalized.val, fun v r h _ => W40TrieGlobalInitial.good v r h⟩
def mask := (1 <<< 17329)-1

def pageNumbers (w page length : Nat) :=
  (List.range length).flatMap fun p =>
    let j := page+p
    bits (256*j) 256 ((((waveMasks[w]?).getD #[])[j]?).getD 0)

def advance {rs : List Region} (old : State rs) (w page length : Nat)
    (new : {b : Board // W40TrieFastSweep.sweepFast ((pageNumbers w page length).map read) mask old.val = b}) :
    State rs := ⟨new.val, by
    intro v r fits rows
    rw [← new.property,W40TrieFastSweep.sweepFast_eq]
    apply sweep_good _ _ (old.property v r fits rows)
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact rows j⟩

private theorem bit_live {r n : Nat} (h : r < n) : ((1 <<< n)-1).testBit r = true := by
  simp [Nat.one_shiftLeft,h]

theorem refute {rs : List Region} (last : State rs) (width : size rs = 17329)
    (closed : (conflicts last.val 1040 &&& mask) == mask)
    (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) (c : Region) (mem : c ∈ rs) (holds' : holds v c) : False := by
  obtain ⟨r,_,bound,fit⟩ := select_world rs mem holds' 0
  have clear := conflicts_clear (last.property v r fit rows) 1040
  have below : r < 17329 := by omega
  have eq : conflicts last.val 1040 &&& mask = mask := beq_iff_eq.mp closed
  have bit := congrArg (fun m : Nat => m.testBit r) eq
  have hit : mask.testBit r = true := bit_live below
  simp only [Nat.testBit_and,clear,Bool.false_and,hit] at bit
  cases bit

theorem result {i : Nat} (low : i < 1899) (audit : Audited) (last : State members)
    (closed : (conflicts last.val 1040 &&& mask) == mask) {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  apply refute last W40TrieGlobalInitial.width closed _ (tableModels audit pk hn (W40Rules.fixedUnits_hold x y z w)) (regionAt i)
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  · exact compatible (treeAt i) hp hq
end W40WaveTape
#print axioms W40WaveTape.result
