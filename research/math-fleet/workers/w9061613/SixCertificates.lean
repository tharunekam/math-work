import OMAReductions.R_oeis_a214294_R2

open OMA.S_oeis_a214294

namespace PentominoHoleExclusions

-- The area identity is transcribed from the registered R2 reduction by
-- diptobiswas, where it is private. The case ranges follow lania980's
-- global upper-bound certificate, release 8d97b0a90ad3ee2b2d66776a613508d090fcb2b9.

theorem area {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card + 5*F.card = n^2 := by
  let shift (x y : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    ⟨fun p => (x+p.1,y+p.2),by rintro ⟨r,c⟩ ⟨s,t⟩ h; apply Prod.ext <;> simp_all⟩

  have vcard (u v a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
      (vCells u v a b).card = 5 := by
    have move : (vCells 0 0 a b).map (shift u v) = vCells u v a b := by
      ext p
      simp only [vCells,Finset.map_union,Finset.mem_union,Finset.mem_map,
        Finset.mem_image,Finset.mem_range,Nat.zero_add]
      constructor
      · rintro (⟨_,⟨k,hk,rfl⟩,rfl⟩|⟨_,⟨k,hk,rfl⟩,rfl⟩)
        · exact Or.inl ⟨k,hk,rfl⟩
        · exact Or.inr ⟨k,hk,rfl⟩
      · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
        · exact Or.inl ⟨_,⟨k,hk,rfl⟩,rfl⟩
        · exact Or.inr ⟨_,⟨k,hk,rfl⟩,rfl⟩
    rw [← move, Finset.card_map]
    interval_cases a <;> interval_cases b <;> decide

  let board (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)

  let unused (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) := board n \ F.biUnion id
  change (unused n F).card + 5*F.card = n^2
  have sub : F.biUnion id ⊆ board n := by
    intro p hp
    obtain ⟨t,ht,hu⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := h.1 t ht
    change p ∈ vCells i j a b at hu
    rcases p with ⟨r,c⟩
    simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at hu
    simp only [board,Finset.mem_product,Finset.mem_range]
    rcases hu with ⟨k,hk,hr,hc⟩|⟨k,hk,hr,hc⟩ <;> omega
  have covered : (F.biUnion id).card=5*F.card := by
    rw [Finset.card_biUnion h.2]
    calc
      _ = ∑ _t ∈ F, 5 := by
        apply Finset.sum_congr rfl; intro t ht
        obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := h.1 t ht
        exact vcard i j a b ha hb
      _ = _ := by simp [Nat.mul_comm]
  have e := Finset.card_sdiff_add_card_eq_card sub
  simpa [unused,covered,board,pow_two] using e

/-- Every small side requiring a nine-hole physical certificate. -/
theorem nine_small_sides (n tiles : ℕ) (hn : 17 ≤ n) (small : n < 30)
    (area_eq : 9 + 5 * tiles = n ^ 2) :
    n ∈ ([17, 18, 22, 23, 27, 28] : List ℕ) := by
  interval_cases n <;> norm_num at * <;> omega

/-- Every small side requiring a ten-hole physical certificate. -/
theorem ten_small_sides (n tiles : ℕ) (hn : 17 ≤ n) (small : n < 50)
    (area_eq : 10 + 5 * tiles = n ^ 2) :
    n ∈ ([20, 25, 30, 35, 40, 45] : List ℕ) := by
  interval_cases n <;> norm_num at * <;> omega

/-- Every small side requiring an eleven-hole physical certificate. -/
theorem eleven_small_sides (n tiles : ℕ) (hn : 17 ≤ n) (small : n < 68)
    (area_eq : 11 + 5 * tiles = n ^ 2) :
    n ∈ ([19, 21, 24, 26, 29, 31, 34, 36, 39, 41, 44, 46, 49, 51, 54, 56, 59, 61, 64, 66] : List ℕ) := by
  interval_cases n <;> norm_num at * <;> omega

abbrev HoleCount (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) :=
  (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card

def Excluded (n holes : ℕ) : Prop :=
  ∀ F, IsPacking n F → HoleCount n F ≠ holes

/-- Assemble six independently replayable cases of the geometric certificates. -/
theorem of_six_certificates
    (small9 : ∀ n ∈ ([17, 18, 22, 23, 27, 28] : List ℕ), Excluded n 9)
    (large9 : ∀ n ≥ 30, Excluded n 9)
    (small10 : ∀ n ∈ ([20, 25, 30, 35, 40, 45] : List ℕ), Excluded n 10)
    (large10 : ∀ n ≥ 50, Excluded n 10)
    (small11 : ∀ n ∈ ([19, 21, 24, 26, 29, 31, 34, 36, 39, 41, 44, 46, 49, 51, 54, 56, 59, 61, 64, 66] : List ℕ), Excluded n 11)
    (large11 : ∀ n ≥ 68, Excluded n 11) : OMA.R_oeis_a214294_R2.H2 := by
  intro n hn F pack
  intro count _ _
  have ha : HoleCount n F + 5 * F.card = n ^ 2 := area pack
  rcases count with h | h | h
  · by_cases bound : n < 30
    · change HoleCount n F = 9 at h
      rw [h] at ha
      exact small9 n (nine_small_sides n F.card hn bound ha) F pack h
    · exact large9 n (by omega) F pack h
  · by_cases bound : n < 50
    · change HoleCount n F = 10 at h
      rw [h] at ha
      exact small10 n (ten_small_sides n F.card hn bound ha) F pack h
    · exact large10 n (by omega) F pack h
  · by_cases bound : n < 68
    · change HoleCount n F = 11 at h
      rw [h] at ha
      exact small11 n (eleven_small_sides n F.card hn bound ha) F pack h
    · exact large11 n (by omega) F pack h

end PentominoHoleExclusions

#print axioms PentominoHoleExclusions.nine_small_sides
#print axioms PentominoHoleExclusions.ten_small_sides
#print axioms PentominoHoleExclusions.eleven_small_sides
#print axioms PentominoHoleExclusions.of_six_certificates
