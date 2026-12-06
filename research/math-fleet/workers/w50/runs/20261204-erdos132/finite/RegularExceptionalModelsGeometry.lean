import PlanarGram
import RegularChordFibers
import Mathlib.Tactic

namespace Erdos132.RegularExceptionalModels

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.RegularChordOrder (sqChord angle count chord_strict folded_square)

abbrev Slot := Fin 157

/-- The 156 slots of the regular polygon and a single slot for its center. -/
noncomputable def rim (k : ℕ) : Plane :=
  WithLp.toLp 2 (![Real.cos (angle 156 0 k), Real.sin (angle 156 0 k)] : Fin 2 → ℝ)

noncomputable def site (a : Slot) : Plane := if a.val = 156 then 0 else rim a.val

/-- Squared-distance index on the closed upper semicircle. Center-to-rim
distance is the chord with central angle π/3. -/
def row (a b : Slot) : ℕ :=
  if a = b then 0 else if a.val = 156 ∨ b.val = 156 then 26 else
    let k := max a.val b.val - min a.val b.val
    min k (156-k)

private theorem row_comm (a b : Slot) : row a b = row b a := by
  by_cases h : a = b
  · subst b
    rfl
  simp only [row,if_neg h,if_neg (Ne.symm h)]
  have c : (a.val = 156 ∨ b.val = 156) = (b.val = 156 ∨ a.val = 156) := propext or_comm
  rw [c,max_comm a.val b.val,min_comm a.val b.val]

private theorem row_lt (a b : Slot) : row a b < count 156 0 := by
  change row a b < 79
  unfold row
  split
  · decide
  split
  · decide
  dsimp only
  omega

private theorem row_zero (a b : Slot) : row a b = 0 ↔ a = b := by
  constructor
  · intro zero
    by_contra ne
    have neval : a.val ≠ b.val := fun h => ne (Fin.ext h)
    unfold row at zero
    rw [if_neg ne] at zero
    split at zero
    · omega
    · have ah := a.isLt
      have bh := b.isLt
      omega
  · rintro rfl
    simp [row]

private theorem sq_comm (a b : Plane) : sqDist a b = sqDist b a := by
  simp only [sqDist, dist_comm a b]

private theorem rim_zero (k : ℕ) : sqDist (rim k) 0 = 1 := by
  rw [sqDist_coords]
  change (Real.cos (angle 156 0 k)-0)^2 + (Real.sin (angle 156 0 k)-0)^2 = 1
  simpa only [sub_zero,add_comm] using Real.sin_sq_add_cos_sq (angle 156 0 k)

private theorem rim_rim {a b : ℕ} (le : a ≤ b) :
    sqDist (rim a) (rim b) = sqChord 156 0 1 1 (b-a) := by
  have phase : angle 156 0 (b-a) = angle 156 0 b-angle 156 0 a := by
    unfold angle
    push_cast [Nat.cast_sub le]
    ring
  rw [sqDist_coords]
  change (Real.cos (angle 156 0 a)-Real.cos (angle 156 0 b))^2 +
    (Real.sin (angle 156 0 a)-Real.sin (angle 156 0 b))^2 = _
  rw [sqChord,phase,Real.cos_sub]
  nlinarith only [Real.sin_sq_add_cos_sq (angle 156 0 a),
    Real.sin_sq_add_cos_sq (angle 156 0 b)]

private theorem chord_zero : sqChord 156 0 1 1 0 = 0 := by
  norm_num [sqChord,angle]

private theorem chord_center : sqChord 156 0 1 1 26 = 1 := by
  have phase : angle 156 0 26 = Real.pi / 3 := by
    norm_num [angle] <;> ring
  rw [sqChord,phase,Real.cos_pi_div_three]
  norm_num

private theorem ordered {a b : Slot} (le : a.val ≤ b.val) :
    sqDist (site a) (site b) = sqChord 156 0 1 1 (row a b) := by
  by_cases eq : a = b
  · subst b
    simp [row,sqDist,chord_zero]
  by_cases aa : a.val = 156
  · exfalso
    apply eq
    apply Fin.ext
    have := b.isLt
    omega
  by_cases bb : b.val = 156
  · simp [site,aa,bb,row,eq,chord_center,rim_zero]
  have smaller : b.val-a.val < 156 := by
    have := b.isLt
    omega
  simp only [site,if_neg aa,if_neg bb,row,if_neg eq,aa,bb,false_or,if_false,
    Nat.max_eq_right le,Nat.min_eq_left le]
  rw [rim_rim le]
  exact (folded_square (n:=156) (p:=0) (by decide) (by decide) smaller 1 1).symm

theorem squared_distance (a b : Slot) :
    sqDist (site a) (site b) = sqChord 156 0 1 1 (row a b) := by
  rcases le_total a.val b.val with h | h
  · exact ordered h
  · rw [sq_comm,row_comm]
    exact ordered h

theorem length_iff {a b c d : Slot} :
    dist (site a) (site b) = dist (site c) (site d) ↔ row a b = row c d := by
  let i : Fin (count 156 0) := ⟨row a b,row_lt _ _⟩
  let j : Fin (count 156 0) := ⟨row c d,row_lt _ _⟩
  constructor
  · intro e
    have s : sqDist (site a) (site b) = sqDist (site c) (site d) :=
      congrArg (fun x : ℝ => x^2) e
    rw [squared_distance,squared_distance] at s
    have ij : i = j := (chord_strict (n:=156) (p:=0) (r:=1) (s:=1)
      (by decide) (by decide) (by norm_num) (by norm_num)).injective s
    exact congrArg Fin.val ij
  · intro e
    have h := (squared_distance a b).trans
      ((congrArg (sqChord 156 0 1 1) e).trans (squared_distance c d).symm)
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt h

noncomputable def siteEmbedding : Slot ↪ Plane where
  toFun := site
  inj' := by
    intro a b h
    have eq : dist (site a) (site b) = dist (site a) (site a) := by rw [h]
    have e := length_iff.mp eq
    exact (row_zero a b).mp (e.trans ((row_zero a a).mpr rfl))

end Erdos132.RegularExceptionalModels

#print axioms Erdos132.RegularExceptionalModels.squared_distance
#print axioms Erdos132.RegularExceptionalModels.length_iff
#print axioms Erdos132.RegularExceptionalModels.siteEmbedding
