import GlobalInitial
namespace W40SeededCheck
open W40Joint W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection W40PairData W40FullPairs
def cachedCheck (n : Nat) (b : Board) (ws : List Nat) : Bool :=
  let m := (1 <<< n)-1
  (conflicts (applyWaves m b ws) 1040 &&& m) == m

def closed := cachedCheck 17329 W40TrieGlobalInitial.normalized.val (List.range waveMasks.size)

theorem checked_cache_eq (rs : List Region) (n : Nat) (width : W40SharedWorlds.size rs = n)
    (cache : {b : Board // W40SharedWorlds.populate rs 0 ⟨W40SharedWorlds.size rs,.empty⟩ = b}) (ws : List Nat) :
    cachedCheck n cache.val ws = checkRegions rs ws := by
  unfold cachedCheck checkRegions
  rw [← cache.property, ← width, Nat.one_shiftLeft]

set_option maxRecDepth 16384 in
theorem closed_eq : closed = checkRegions members (List.range waveMasks.size) :=
  checked_cache_eq members 17329 W40TrieGlobalInitial.width W40TrieGlobalInitial.normalized (List.range waveMasks.size)

def Passed := Audited ∧ closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h := by
  have mem : regionAt i ∈ members := List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  exact bindRegion members _ verified.1 (closed_eq ▸ verified.2) (treeAt i) mem hp hq
end W40SeededCheck
#print axioms W40SeededCheck.closed_eq
#print axioms W40SeededCheck.geometric
