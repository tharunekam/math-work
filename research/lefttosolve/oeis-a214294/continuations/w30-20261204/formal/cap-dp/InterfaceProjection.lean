import PhysicalProjection
import LowerTransfer

/-! Identify the transfer output with the actual occupation inherited from the upper cap. -/
namespace CapDP.InterfaceProjection
open OMA.S_oeis_a214294 Packing33Pilot CapDP.GeometryTransfer CapDP.PhysicalProjection

def upperCovered (F : Family) (k : Nat) : Tile :=
  (Finset.range 31).biUnion (columnCover F k)

def actualMask (F : Family) (k c : Nat) : Finset Nat :=
  CapDP.LowerTransfer.rowsAt (upperCovered F k) c \ Finset.range k

theorem column_hit_bounds {F : Family} {k j r c : Nat} (hit : (r,c) ∈ columnCover F k j) :
    j < 31 ∧ j ≤ c ∧ c < j+3 := by
  obtain ⟨g,hg,_,hs⟩ := (mem_poolCover ..).mp hit
  obtain ⟨d,hd,hc,_⟩ := (mem_stamp ..).mp hs
  by_cases hj : j+3 ≤ 33
  · omega
  · simp [columnTiles,hj] at hg

theorem upper_ages {F : Family} (valid : IsPacking 33 F) (k c r : Nat) :
    (r,c) ∈ upperCovered F k ↔
      r ∈ (aged valid k c 2).last ∨ r ∈ (aged valid k c 1).middle ∨
      r ∈ (aged valid k c 0).first := by
  have a := aged_hit valid k c 2 0 r (by decide)
  have b := aged_hit valid k c 1 0 r (by decide)
  have d := aged_hit valid k c 0 0 r (by decide)
  simp [lane] at a b d
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,hj,hh⟩ := column_hit_bounds hit
    rcases (show j+2=c ∨ j+1=c ∨ j=c by omega) with eq | eq | eq
    · exact Or.inl (a.mpr ⟨by omega,by simpa only [show c-2 = j by omega] using hit⟩)
    · exact Or.inr (Or.inl (b.mpr ⟨by omega,by simpa only [show c-1 = j by omega] using hit⟩))
    · exact Or.inr (Or.inr (d.mpr (by simpa only [eq] using hit)))
  · have fromCol (j : Nat) (h : (r,c) ∈ columnCover F k j) : (r,c) ∈ upperCovered F k :=
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (column_hit_bounds h).1,h⟩
    rintro (h | h | h)
    · exact fromCol _ (a.mp h).2
    · exact fromCol _ (b.mp h).2
    · exact fromCol _ (d.mp h)

theorem emitted_eq_actualMask {F : Family} (valid : IsPacking 33 F) (k c : Nat) :
    emitted (Finset.range k) (pending (aged valid k c 2) (aged valid k c 1)) (actualGroup valid k c) =
      actualMask F k c := by
  have z : aged valid k c 0 = actualGroup valid k c := by simp [aged]
  ext r
  rw [←z]
  simp only [emitted,pending,actualMask,Finset.mem_sdiff,Finset.mem_union,
    CapDP.LowerTransfer.mem_rowsAt,upper_ages valid]
  tauto

theorem mem_actualMask (F : Family) (k c r : Nat) :
    r ∈ actualMask F k c ↔ (r,c) ∈ upperCovered F k ∧ k ≤ r := by
  simp only [actualMask, Finset.mem_sdiff, CapDP.LowerTransfer.mem_rowsAt, Finset.mem_range, not_lt]

theorem overhang_bound {F : Family} {k c r : Nat} (hit : (r,c) ∈ upperCovered F k) :
    r < k+2 := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨g,hg,_,hp⟩ := (mem_poolCover ..).mp hj
  obtain ⟨row,hrow,b,q,rfl⟩ := legal_origin hg
  rw [stamp_tile] at hp
  have upper := ((Packing33Pilot.mem_shape (bit_le b) (bit_le q)).mp hp).2.1
  omega

theorem physical_interface_rows {F : Family} {c r : Nat} (h : r ∈ actualMask F 16 c) :
    r = 16 ∨ r = 17 := by
  obtain ⟨hit,low⟩ := (mem_actualMask ..).mp h
  have high := overhang_bound hit
  omega

theorem lower_tile_disjoint {F : Family} (valid : IsPacking 33 F) {k i j a b : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hk : k ≤ i) (ht : vCells i j a b ∈ F) :
    Disjoint (vCells i j a b) (upperCovered F k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hu
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨g,hg,hF,hp'⟩ := (mem_poolCover ..).mp hc
  obtain ⟨u,hu,bottom,right,rfl⟩ := legal_origin hg
  have ne : vCells i j a b ≠ stamp c (tile u bottom right) := by
    intro eq
    rw [stamp_tile] at eq
    have rowEq := (Packing33Pilot.anchor_orient_injective ha hb (bit_le bottom) (bit_le right) eq).1
    omega
  exact Finset.disjoint_left.mp (valid.2 ht hF ne) hp hp'

def maskColumns (F : Family) (k : Nat) : Nat → Nat → List (Finset Nat)
  | 0, _ => []
  | n+1, c => actualMask F k c :: maskColumns F k n (c+1)

theorem fixed_output_schedule {F : Family} (valid : IsPacking 33 F) (k n c : Nat) :
    Schedule (Finset.range k) (aged valid k c 2) (aged valid k c 1) (columns F k n c)
      (pending (aged valid k (c+n) 2) (aged valid k (c+n) 1)) (maskColumns F k n c) := by
  induction n generalizing c with
  | zero => exact Schedule.done _ _
  | succ n ih =>
    have rest := ih (c+1)
    have stepA : aged valid k (c+1) 2 = aged valid k c 1 := by
      by_cases pos : 1 ≤ c
      · simp only [aged,if_pos pos,if_pos (show 2 ≤ c+1 by omega),show c+1-2 = c-1 by omega]
      · simp only [aged,if_neg pos,if_neg (show ¬ 2 ≤ c+1 by omega)]
    have stepB : aged valid k (c+1) 1 = actualGroup valid k c := by simp [aged]
    rw [stepA,stepB,show c+1+n = c+(n+1) by omega] at rest
    rw [maskColumns,← emitted_eq_actualMask valid k c]
    exact Schedule.step (chosen_selection valid k c) (actual_fit valid k c) rest

/-- The exact physical inherited interface occurs among the transfer outputs of any registered packing. -/
theorem registered_interface_in_transfer {F : Family} (valid : IsPacking 33 F) (k : Nat) :
    (pending emptyGroup emptyGroup,maskColumns F k 33 0) ∈
      evaluate (Finset.range k) (columns F k 33 0) (pending emptyGroup emptyGroup) := by
  have path := fixed_output_schedule valid k 33 0
  have hl₂ : aged valid k 0 2 = emptyGroup := by simp [aged]
  have hl₁ : aged valid k 0 1 = emptyGroup := by simp [aged]
  have hr₂ : aged valid k 33 2 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 2 ≤ 33)] using beyond_edge valid k 31 (by decide)
  have hr₁ : aged valid k 33 1 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 1 ≤ 33)] using beyond_edge valid k 32 (by decide)
  rw [hl₂,hl₁,show 0+33=33 by decide,hr₂,hr₁] at path
  exact schedule_mem path

end CapDP.InterfaceProjection
