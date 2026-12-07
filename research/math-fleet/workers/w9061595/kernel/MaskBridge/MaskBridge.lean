import EncodedBlocks

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact 165 by 165 table: pair masks intersect exactly when two decoded
triples share at least two points. -/
theorem mask_table : ∀ i j : Fin 165, (pairMask i.val &&& pairMask j.val = 0) ↔
    (decodeBlock i.val ∩ decodeBlock j.val).card ≤ 1 := by
  decide +kernel

private theorem occupied_disjoint (s : State) (v k : Nat)
    (hk : k &&& v = 0) (h : ∀ t ∈ s, pairMask t &&& v = 0) :
    (s.foldl (fun a t => a ||| pairMask t) k) &&& v = 0 := by
  induction s generalizing k with
  | nil => exact hk
  | cons a s ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Nat.and_or_distrib_right,hk,h a (by simp)]
      decide
    · exact fun t ht => h t (List.mem_cons_of_mem a ht)

theorem allowed_from_disjoint {s : State} {i : Nat} (hi : i < 165)
    (bounds : ∀ j ∈ s, j < 165)
    (valid : ∀ E ∈ decodeState s, (E ∩ decodeBlock i).card ≤ 1) :
    allowed s i = true := by
  have clean : occupied s &&& pairMask i = 0 := by
    apply occupied_disjoint s (pairMask i) 0 (by simp)
    intro j hj
    apply (mask_table ⟨j,bounds j hj⟩ ⟨i,hi⟩).2
    apply valid (decodeBlock j)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  simp [allowed,hi,clean]

#print axioms allowed_from_disjoint
end EFL11.CodeBridge
