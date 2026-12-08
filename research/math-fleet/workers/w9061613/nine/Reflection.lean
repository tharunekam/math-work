import LocalObstructions

namespace PentominoCornerPairs

/-- Reflect the row coordinate of an actual cell about the board's midpoint.
The anchor of the reflected three-row bounding square is n-3-i. -/
theorem reflect_row {n i j a b r c : Nat} (hi : i+2 < n) (ha : a ≤ 1) (hr : r < n) :
    Hits (n-3-i) j (1-a) b (n-1-r,c) ↔ Hits i j a b (r,c) := by
  simp only [Hits, Prod.fst, Prod.snd]
  omega

theorem reflect_col {n i j a b r c : Nat} (hj : j+2 < n) (hb : b ≤ 1) (hc : c < n) :
    Hits i (n-3-j) a (1-b) (r,n-1-c) ↔ Hits i j a b (r,c) := by
  simp only [Hits, Prod.fst, Prod.snd]
  omega

/-- Reflecting both axes gives the opposite corner with the same footprint incidence. -/
theorem reflect_both {n i j a b r c : Nat} (hi : i+2 < n) (hj : j+2 < n)
    (ha : a ≤ 1) (hb : b ≤ 1) (hr : r < n) (hc : c < n) :
    Hits (n-3-i) (n-3-j) (1-a) (1-b) (n-1-r,n-1-c) ↔ Hits i j a b (r,c) :=
  (reflect_row hi ha hr).trans (reflect_col hj hb hc)

theorem transpose_hits (i j a b r c : Nat) :
    Hits j i b a (c,r) ↔ Hits i j a b (r,c) := by
  simp only [Hits, Prod.fst, Prod.snd, or_comm]

theorem flip_cell_involution {n r : Nat} (hr : r < n) : n-1-(n-1-r) = r := by omega

theorem flip_anchor_involution {n i : Nat} (hi : i+2 < n) : n-3-(n-3-i) = i := by omega

/-- Convert universe-wide quantification over tiles through a reflected corner
to the same anchor and cell encodings as at the northwest corner. -/
theorem reflected_witness {n r c : Nat} (hr : r < n)
    (selected : Nat → Nat → Nat → Nat → Prop) :
    (∃ i j a b, i+2 < n ∧ a ≤ 1 ∧ selected i j a b ∧ Hits i j a b (r,c)) ↔
    (∃ i j a b, i+2 < n ∧ a ≤ 1 ∧ selected (n-3-i) j (1-a) b ∧
      Hits i j a b (n-1-r,c)) := by
  constructor
  · rintro ⟨i,j,a,b,hi,ha,chosen,covered⟩
    refine ⟨n-3-i,j,1-a,b,by omega,by omega,?_,(reflect_row hi ha hr).mpr covered⟩
    have invol : 1-(1-a) = a := by omega
    simpa only [flip_anchor_involution hi, invol] using chosen
  · rintro ⟨i,j,a,b,hi,ha,chosen,covered⟩
    refine ⟨n-3-i,j,1-a,b,by omega,by omega,chosen,?_⟩
    have hr' : n-1-r < n := by omega
    have hit := (reflect_row hi ha hr').mpr covered
    simpa only [flip_cell_involution hr] using hit

end PentominoCornerPairs

#print axioms PentominoCornerPairs.reflect_both
#print axioms PentominoCornerPairs.reflected_witness
