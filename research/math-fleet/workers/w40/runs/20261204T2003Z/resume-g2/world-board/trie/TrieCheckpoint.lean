import Common

namespace W40TrieCheckpoint
open W40PackedBoard W40SharedWorlds W40SharedGeometry

/-- A normalized board paired with its soundness for every coloring and selected geometric region. -/
abbrev Certified (rs : List Region) := {b : Board // ∀ (v : Nat → Bool) (row : Nat),
  AllFit v row 0 rs → (∀ i, modelsClause v (rule i)) → Good v row b}

def seeded (rs : List Region)
    (cache : {b : Board // populate rs 0 ⟨size rs,.empty⟩ = b}) : Certified rs :=
  ⟨cache.val, by
    intro v row fits _
    rw [← cache.property]
    exact populate_good rs v row 0 _ (W40MaskTrie.empty_good _ _) fits⟩

def next {rs : List Region} (old : Certified rs) (ids : List Nat) (mask : Nat)
    (cache : {b : Board // sweep (ids.map rule) mask old.val = b}) : Certified rs :=
  ⟨cache.val, by
    intro v row fits rules
    rw [← cache.property]
    apply sweep_good _ _ (old.property v row fits rules)
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact rules i⟩

theorem impossible {rs : List Region} (final : Certified rs) {width : Nat}
    (width_eq : size rs = width) (closed : conflicts final.val 1040 &&& (2^width-1) = 2^width-1)
    (v : Nat → Bool) (rules : ∀ i, modelsClause v (rule i))
    (region : Region) (mem : region ∈ rs) (assigned : holds v region) : False := by
  obtain ⟨row,_,bound,fits⟩ := select_world rs mem assigned 0
  have good := final.property v row fits rules
  have clear := conflicts_clear good 1040
  have hbound : row < width := by omega
  have bit := congrArg (fun m : Nat => m.testBit row) closed
  simp [clear,hbound] at bit

theorem target {i group : Nat} (valid : i < 1899) (inGroup : i/64 = group)
    (final : Certified (W40Joint.members group)) {width : Nat}
    (width_eq : size (W40Joint.members group) = width)
    (closed : conflicts final.val 1040 &&& (2^width-1) = 2^width-1)
    {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  apply impossible final width_eq closed _ (fun j => rule_ok pk hn (W40Rules.fixedUnits_hold x y z w) j)
    (W40Joint.regionAt i)
  · simpa [inGroup] using W40Joint.inGroup i valid
  · exact compatible (W40Joint.treeAt i) hp hq

end W40TrieCheckpoint
#print axioms W40TrieCheckpoint.target
