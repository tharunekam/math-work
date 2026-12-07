import ProjectiveIncidences
import NormalizedGrid
import UnitAxisChart

/-! A four-row, five-column projective patch. Rows are ordered U, A, D, B
from the outer row toward the opposite side. Marks are the actual meets of
the supplied row and column covectors. -/

namespace FourPointLines.ProjectiveFourRows

open Lean.Grind
open ProjectiveChart ProjectiveIncidences
open MelchiorIntersections

universe u
variable {K : Type u}

def fourMark [CommRing K] (L : Fin 4 → Triple K) (C : Fin 5 → Triple K)
    (i : Fin 4) (j : Fin 5) : Triple K := cross (L i) (C j)

/-- Ordinary distinctness of marks on each row and column, together with
the two diagonal directions on both strings of three successive rows. -/
structure FourRowPattern [CommRing K] (L : Fin 4 → Triple K) (C : Fin 5 → Triple K) : Prop where
  separateOnColumn : ∀ (i k : Fin 4) (j : Fin 5), i ≠ k →
    cross (fourMark L C i j) (fourMark L C k j) ≠ origin
  separateOnRow : ∀ (i : Fin 4) (j k : Fin 5), j ≠ k →
    cross (fourMark L C i j) (fourMark L C i k) ≠ origin
  diagonals : ∀ (i j k : Fin 5), j.val = i.val+1 → k.val = j.val+1 →
    determinant (fourMark L C 1 i) (fourMark L C 2 j) (fourMark L C 3 k) = 0 ∧
    determinant (fourMark L C 1 k) (fourMark L C 2 j) (fourMark L C 3 i) = 0 ∧
    determinant (fourMark L C 1 j) (fourMark L C 2 k) (fourMark L C 0 i) = 0 ∧
    determinant (fourMark L C 1 j) (fourMark L C 2 i) (fourMark L C 0 k) = 0

private theorem common_column [CommRing K] (r s t c : Triple K) :
    determinant (cross r c) (cross s c) (cross t c) = 0 := by
  dsimp [determinant, evaluate, cross]
  grind

private theorem common_row [CommRing K] (r a b c : Triple K) :
    determinant (cross r a) (cross r b) (cross r c) = 0 := by
  dsimp [determinant, evaluate, cross]
  grind

private theorem affine_determinant [CommRing K] (a b c d e f : K) :
    determinant (point a b) (point c d) (point e f) =
      MelchiorScaling.affineDet a b c d e f := by
  dsimp [determinant, point, evaluate, cross, MelchiorScaling.affineDet]
  grind

private theorem cyclic [CommRing K] (p q r : Triple K) :
    determinant r p q = determinant p q r := by
  dsimp [determinant, evaluate, cross]
  grind

private theorem polynomial_contradiction [Field K] (a b x y s t : Fin 5 → K)
    (a₀ : a 0 = 1) (b₀ : b 0 = 1) (ha₁ : a 1 ≠ 0) (hb₃ : b 3 ≠ 0) (hends : a 4 ≠ 1)
    (huA : (x 0,y 0) ≠ (1,0)) (huB : (x 0,y 0) ≠ (0,1))
    (hs : ∀ j, s j ≠ 0)
    (series : ∀ j, determinant (point (a j) 0) (direction (s j) (t j)) (point 0 (b j)) = 0)
    (slopes : ∀ (i j k : Fin 5), j.val = i.val+1 → k.val = j.val+1 →
      determinant (point (a i) 0) (direction (s j) (t j)) (point 0 (b k)) = 0 ∧
      determinant (point (a k) 0) (direction (s j) (t j)) (point 0 (b i)) = 0 ∧
      determinant (point (a j) 0) (direction (s k) (t k)) (point (x i) (y i)) = 0 ∧
      determinant (point (a j) 0) (direction (s i) (t i)) (point (x k) (y k)) = 0)
    (col : ∀ j, onColumn (a j) (b j) (x j) (y j))
    (outer : determinant (point (x 0) (y 0)) (point (x 2) (y 2)) (point (x 4) (y 4)) = 0) : False := by
  have step (i j k : Fin 5) (hi : j.val = i.val+1) (hj : k.val = j.val+1) :
      a j*b k = a i*b j ∧ a j*b i = a k*b j ∧
      onParallel (a k) (b k) (a j) (x i) (y i) ∧
      onParallel (a i) (b i) (a j) (x k) (y k) := by
    obtain ⟨hf,hb,hu,hv⟩ := slopes i j k hi hj
    exact ⟨matched_intercepts _ _ _ _ _ _ (hs j) (series j) hf,
      matched_intercepts _ _ _ _ _ _ (hs j) (series j) hb,
      parallel_through_mark _ _ _ _ _ _ _ (hs k) (series k) hu,
      parallel_through_mark _ _ _ _ _ _ _ (hs i) (series i) hv⟩
  obtain ⟨e₁,e₂,p₀,p₂⟩ := step 0 1 2 rfl rfl
  obtain ⟨e₃,e₄,_,_⟩ := step 1 2 3 rfl rfl
  obtain ⟨e₅,e₆,p₂',p₄⟩ := step 2 3 4 rfl rfl
  have hn := Erdos101.NormalizedGrid.outer_marks_noncollinear
    (a 1) (a 2) (a 3) (a 4) (b 1) (b 2) (b 3) (b 4)
    (x 0) (y 0) (x 2) (y 2) (x 4) (y 4) ha₁ hb₃ hends huA huB
    (by simpa only [a₀,Semiring.one_mul] using e₁)
    (by rw [b₀,Semiring.mul_one] at e₂; exact (CommSemiring.mul_comm _ _).trans e₂.symm)
    (e₃.trans (CommSemiring.mul_comm _ _)) ((CommSemiring.mul_comm _ _).trans e₄.symm)
    (e₅.trans (CommSemiring.mul_comm _ _)) ((CommSemiring.mul_comm _ _).trans e₆.symm)
    (by simpa only [a₀,b₀] using col 0) p₀ (col 2) p₂'
    (by simpa only [a₀,b₀] using p₂) (col 4) p₄
  exact hn ((affine_determinant _ _ _ _ _ _).symm.trans outer)

private theorem nonzero_product [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  cases Field.of_mul_eq_zero h with
  | inl h => exact ha h
  | inr h => exact hb h

private theorem scale_eval [CommRing K] (s : K) (v p : Triple K) :
    evaluate (scale s v) p = s * evaluate v p := by
  dsimp [evaluate, scale]
  grind

private theorem to_direction [CommRing K] (p : Triple K) (h : p.z=0) :
    p = direction p.x p.y := by
  cases p with
  | mk x y z =>
    change z = 0 at h
    rw [h]
    rfl

private theorem in_frame [Field K] (L : Fin 4 → Triple K) (C : Fin 5 → Triple K)
    (g : FourRowPattern L C) (sx sy : K) (hsx : sx ≠ 0) (hsy : sy ≠ 0)
    (frame : determinant (scale sx (L 3)) (scale sy (L 1)) (L 2) ≠ 0)
    (unitA : affinePair (coordinates (scale sx (L 3)) (scale sy (L 1)) (L 2)
      (fourMark L C 1 0)) = (1,0))
    (unitB : affinePair (coordinates (scale sx (L 3)) (scale sy (L 1)) (L 2)
      (fourMark L C 3 0)) = (0,1)) : False := by
  let P := fourMark L C
  let T := coordinates (scale sx (L 3)) (scale sy (L 1)) (L 2)
  let A (j : Fin 5) := affinePair (T (P 1 j))
  let B (j : Fin 5) := affinePair (T (P 3 j))
  let U (j : Fin 5) := affinePair (T (P 0 j))
  let a (j : Fin 5) := (A j).1
  let b (j : Fin 5) := (B j).2
  let x (j : Fin 5) := (U j).1
  let y (j : Fin 5) := (U j).2
  let s (j : Fin 5) := (T (P 2 j)).x
  let t (j : Fin 5) := (T (P 2 j)).y
  have sep (i k : Fin 4) (j : Fin 5) (hik : i ≠ k) : evaluate (L i) (P k j) ≠ 0 :=
    mark_off_other_row _ _ _ (g.separateOnColumn i k j hik)
  have finite (i : Fin 4) (j : Fin 5) (hi : (2:Fin 4) ≠ i) : (T (P i j)).z ≠ 0 :=
    sep 2 i j hi
  have same (i : Fin 4) (j : Fin 5) : evaluate (L i) (P i j) = 0 := (mark_incident _ _).1
  have az (j : Fin 5) : (A j).2 = 0 := by
    change Inv.inv (T (P 1 j)).z * evaluate (scale sy (L 1)) (P 1 j) = 0
    rw [scale_eval, same, Semiring.mul_zero, Semiring.mul_zero]
  have bz (j : Fin 5) : (B j).1 = 0 := by
    change Inv.inv (T (P 3 j)).z * evaluate (scale sx (L 3)) (P 3 j) = 0
    rw [scale_eval, same, Semiring.mul_zero, Semiring.mul_zero]
  have an (j : Fin 5) : a j ≠ 0 := by
    change Inv.inv (T (P 1 j)).z * evaluate (scale sx (L 3)) (P 1 j) ≠ 0
    rw [scale_eval]
    exact nonzero_product (fun e => finite 1 j (by decide) (Field.inv_eq_zero_iff.mp e))
      (nonzero_product hsx (sep 3 1 j (by decide)))
  have bn (j : Fin 5) : b j ≠ 0 := by
    change Inv.inv (T (P 3 j)).z * evaluate (scale sy (L 1)) (P 3 j) ≠ 0
    rw [scale_eval]
    exact nonzero_product (fun e => finite 3 j (by decide) (Field.inv_eq_zero_iff.mp e))
      (nonzero_product hsy (sep 1 3 j (by decide)))
  have sn (j : Fin 5) : s j ≠ 0 := by
    change evaluate (scale sx (L 3)) (P 2 j) ≠ 0
    rw [scale_eval]
    exact nonzero_product hsx (sep 3 2 j (by decide))
  have a₀ : a 0=1 := congrArg Prod.fst unitA
  have b₀ : b 0=1 := congrArg Prod.snd unitB
  have aEnds : a 4 ≠ 1 := by
    intro h
    apply g.separateOnRow 1 4 0 (by decide)
    apply (marked_pair_eq_iff _ _ _ _ _ frame (finite 1 4 (by decide)) (finite 1 0 (by decide))).1
    exact Prod.ext (h.trans a₀.symm) ((az 4).trans (az 0).symm)
  have ua : (x 0,y 0) ≠ (1,0) := by
    intro h
    apply g.separateOnColumn 0 1 0 (by decide)
    apply (marked_pair_eq_iff _ _ _ _ _ frame (finite 0 0 (by decide)) (finite 1 0 (by decide))).1
    exact h.trans unitA.symm
  have ub : (x 0,y 0) ≠ (0,1) := by
    intro h
    apply g.separateOnColumn 0 3 0 (by decide)
    apply (marked_pair_eq_iff _ _ _ _ _ frame (finite 0 0 (by decide)) (finite 3 0 (by decide))).1
    exact h.trans unitB.symm
  have pA (j : Fin 5) : affineRepresentative (T (P 1 j)) = point (a j) 0 := by
    calc affineRepresentative (T (P 1 j)) = point (a j) ((A j).2) :=
           (point_of_affine_pair _ (finite 1 j (by decide))).symm
         _ = _ := by rw [az]
  have pB (j : Fin 5) : affineRepresentative (T (P 3 j)) = point 0 (b j) := by
    calc affineRepresentative (T (P 3 j)) = point ((B j).1) (b j) :=
           (point_of_affine_pair _ (finite 3 j (by decide))).symm
         _ = _ := by rw [bz]
  have pU (j : Fin 5) : affineRepresentative (T (P 0 j)) = point (x j) (y j) :=
    (point_of_affine_pair _ (finite 0 j (by decide))).symm
  have pD (j : Fin 5) : T (P 2 j) = direction (s j) (t j) := to_direction _ (same 2 j)
  have move (p q r : Triple K) (h : determinant p q r=0) : determinant (T p) (T q) (T r)=0 :=
    (collinear_iff _ _ _ _ _ _ frame).2 h
  have chordB (i j k : Fin 5) (h : determinant (P 1 i) (P 2 j) (P 3 k)=0) :
      determinant (point (a i) 0) (direction (s j) (t j)) (point 0 (b k))=0 := by
    rw [← pA, ← pD, ← pB]
    exact normalize_chord _ _ _ (move _ _ _ h)
  have chordU (i j k : Fin 5) (h : determinant (P 1 i) (P 2 j) (P 0 k)=0) :
      determinant (point (a i) 0) (direction (s j) (t j)) (point (x k) (y k))=0 := by
    rw [← pA, ← pD, ← pU]
    exact normalize_chord _ _ _ (move _ _ _ h)
  apply polynomial_contradiction a b x y s t a₀ b₀ (an 1) (bn 3) aEnds ua ub sn
  · intro j
    exact chordB j j j (common_column _ _ _ _)
  · intro i j k hi hj
    obtain ⟨f,bk,uf,ubk⟩ := g.diagonals i j k hi hj
    exact ⟨chordB i j k f, chordB k j i bk, chordU j k i uf, chordU j i k ubk⟩
  · intro j
    apply (column_iff _ _ _ _).1
    rw [← pA, ← pB, ← pU]
    exact normalize_finite_triple _ _ _ (move _ _ _ (common_column _ _ _ _))
  · rw [← pU, ← pU, ← pU]
    exact normalize_finite_triple _ _ _ (move _ _ _ (common_row _ _ _ _))

/-- A genuine four-row patch forces the three rows opposite its outer
row to have vanishing determinant. The hypotheses concern the original
homogeneous marks, before any projective change of coordinates. -/
theorem middle_triple_dependent [Field K] (L : Fin 4 → Triple K) (C : Fin 5 → Triple K)
    (g : FourRowPattern L C) : determinant (L 1) (L 2) (L 3) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hframe : determinant (L 3) (L 1) (L 2) ≠ 0 :=
    fun h => hn ((cyclic (L 1) (L 2) (L 3)).symm.trans h)
  obtain ⟨sx,sy,hsx,hsy,hdet,unitA,unitB⟩ :=
    UnitAxisChart.exists_unit_axis_chart (L 3) (L 1) (L 2) (C 0) hframe
      (g.separateOnColumn 3 1 0 (by decide)) (g.separateOnColumn 2 1 0 (by decide))
      (g.separateOnColumn 2 3 0 (by decide))
  exact in_frame L C g sx sy hsx hsy hdet unitA unitB

#print axioms middle_triple_dependent

end FourPointLines.ProjectiveFourRows
