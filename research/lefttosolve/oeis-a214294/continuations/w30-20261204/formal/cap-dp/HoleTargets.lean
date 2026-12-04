import PhysicalProjection
import LowerTransfer

namespace CapDP.PhysicalProjection
open OMA.S_oeis_a214294 Packing33Pilot

theorem mem_required_iff_not_hole (F : Family) (k c r : Nat) (hk : k ≤ 33) (hc : c < 33) :
    r ∈ (requiredColumn F k c).required ↔ r < k ∧ (r,c) ∉ Packing33Pilot.holes 33 F := by
  simp only [requiredColumn,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hr,hit⟩
    exact ⟨hr,fun hole => (Finset.mem_sdiff.mp hole).2 hit⟩
  · rintro ⟨hr,no⟩
    refine ⟨hr,?_⟩
    by_contra miss
    have inside : (r,c) ∈ Packing33Pilot.board 33 := Packing33Pilot.mem_board.mpr ⟨by omega,hc⟩
    exact no (Finset.mem_sdiff.mpr ⟨inside,miss⟩)

theorem required_eq_hole_complement (F : Family) (k c : Nat) (hk : k ≤ 33) (hc : c < 33) :
    (requiredColumn F k c).required =
      Finset.range k \ CapDP.LowerTransfer.rowsAt (Packing33Pilot.holes 33 F) c := by
  ext r
  rw [mem_required_iff_not_hole F k c r hk hc]
  simp only [Finset.mem_sdiff, Finset.mem_range, CapDP.LowerTransfer.mem_rowsAt]

end CapDP.PhysicalProjection
