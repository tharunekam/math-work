import FaceHalfBasis
import GraphBilinearTransfer
import H1Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators
open W113Vega13
namespace VegaFaceHalves.Physical
open VegaFaceHalves
open VegaC00Primitive
noncomputable section

abbrev V := Fin 13

def atomWeight (a : Atom) (i : V) : ℝ :=
  (numerator a i.val : ℝ) / (denominator a : ℝ)

def pointWeight (p : Point) (i : V) : ℝ :=
  (coordinate p i.val : ℝ) / (p.2 : ℝ)

def triangleWeight (a b c : Atom) (u x y : ℝ) (v : Vertex) : ℝ :=
  u * atomWeight a (FlatVega.flatten v) + x * atomWeight b (FlatVega.flatten v) +
    y * atomWeight c (FlatVega.flatten v)

/-- Uniform mass u, normalized cycle masses x and y, on the original vertex type. -/
def originalWeight (c d : Nat) (u x y : ℝ) (v : Vertex) : ℝ :=
  u/13 + (if bit c (FlatVega.flatten v).val then x/5 else 0) +
    (if bit d (FlatVega.flatten v).val then y/5 else 0)

private theorem denominator_positive (a : Atom) : 0 < denominator a := by
  cases a <;> simp [denominator]

private theorem nat_sum (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = tabulateSum n f := by
  induction n with
  | zero => simp [tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val) + f n = tabulateSum n f + f n
    rw [ih]

set_option maxRecDepth 32000 in
private theorem original_edge : ∀ i j : V, edge i.val j.val = true ↔ FlatVega.graph i j := by
  decide +kernel

private theorem native_product (f g : Nat → Nat) :
    (∑ i : V, ∑ j : V, if FlatVega.graph i j then f i.val * g j.val else 0) =
      VegaC00Primitive.energy f g := by
  unfold VegaC00Primitive.energy
  rw [← nat_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← nat_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : edge i.val j.val with
  | false =>
    have na : ¬ FlatVega.graph i j := by
      intro ha
      have e := (original_edge i j).mpr ha
      simp [h] at e
    simp [choose, h, na]
  | true =>
    have ha := (original_edge i j).mp h
    simp [choose, h, ha]

private theorem point_form (p q : Point) :
    VegaTransport.form FlatVega.graph (pointWeight p) (pointWeight q) =
      (VegaC00Primitive.energy (coordinate p) (coordinate q) : ℝ) /
        ((p.2 : ℝ) * (q.2 : ℝ)) := by
  rw [← native_product]
  unfold VegaTransport.form
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : FlatVega.graph i j
  · simp only [if_pos e, pointWeight, Nat.cast_mul, div_mul_div_comm]
  · simp only [if_neg e, Nat.cast_zero, zero_div]

private theorem real_fit {a : Atom} {p : Point} (h : fits a p = true) :
    0 < (p.2 : ℝ) ∧ (∑ i, pointWeight p i) = 1/2 ∧
      ∀ i, 0 ≤ pointWeight p i ∧ pointWeight p i ≤ atomWeight a i := by
  obtain ⟨den, mass, box⟩ := fit_sound h
  have dp : 0 < p.2 := den.symm ▸ denominator_positive a
  have dpR : 0 < (p.2 : ℝ) := by exact_mod_cast dp
  have massR : 2 * (tabulateSum 13 (coordinate p) : ℝ) = (p.2 : ℝ) := by exact_mod_cast mass
  refine ⟨dpR, ?_, ?_⟩
  · calc
      _ = (tabulateSum 13 (coordinate p) : ℝ) / (p.2 : ℝ) := by
        rw [← nat_sum]
        simp only [pointWeight, Nat.cast_sum, Finset.sum_div]
      _ = _ := by apply (div_eq_iff dpR.ne').mpr; linarith only [massR]
  · intro i
    have hle : (coordinate p i.val : ℝ) ≤ (numerator a i.val : ℝ) := by exact_mod_cast box i
    unfold pointWeight atomWeight
    rw [← den]
    exact ⟨div_nonneg (Nat.cast_nonneg _) dpR.le, div_le_div_of_nonneg_right hle dpR.le⟩

private theorem real_bound {p q : Point} (hp : 0 < (p.2 : ℝ)) (hq : 0 < (q.2 : ℝ))
    (bound : 25 * VegaC00Primitive.energy (coordinate p) (coordinate q) ≤ p.2 * q.2) :
    VegaTransport.form FlatVega.graph (pointWeight p) (pointWeight q) ≤ 1/25 := by
  have hr : 25 * (VegaC00Primitive.energy (coordinate p) (coordinate q) : ℝ) ≤
      (p.2 : ℝ) * (q.2 : ℝ) := by exact_mod_cast bound
  rw [point_form, div_le_iff₀ (mul_pos hp hq)]
  linarith only [hr]

private def three {T : Type} (a b c : T) : Fin 3 → T :=
  Fin.cases a (Fin.cases b (fun _ => c))

/-- A single typed triangle gives a sparse half for every real barycentric mixture. -/
theorem triangle_sparse_half {a b c : Atom} (t : Triangle a b c)
    (u x y : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : u+x+y=1) :
    SparseHalf (triangleWeight a b c u x y) := by
  let A := three a b c
  let P := three t.p0 t.p1 t.p2
  let w := three u x y
  have hf (i : Fin 3) : fits (A i) (P i) = true := by
    fin_cases i <;> first | exact t.f0 | exact t.f1 | exact t.f2
  have w0 (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> first | exact hu | exact hx | exact hy
  have w1 : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    exact sum
  have qq (i j : Fin 3) :
      25 * VegaC00Primitive.energy (coordinate (P i)) (coordinate (P j)) ≤ (P i).2 * (P j).2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (bounds_of_pair t.q00).1
      | exact (bounds_of_pair t.q01).1
      | exact (bounds_of_pair t.q01).2
      | exact (bounds_of_pair t.q02).1
      | exact (bounds_of_pair t.q02).2
      | exact (bounds_of_pair t.q11).1
      | exact (bounds_of_pair t.q12).1
      | exact (bounds_of_pair t.q12).2
      | exact (bounds_of_pair t.q22).1
  have H (i j : Fin 3) : (∑ _ : Unit, VegaTransport.form FlatVega.graph
      (pointWeight (P i)) (pointWeight (P j))) ≤ 1/25 := by
    simpa using real_bound (real_fit (hf i)).1 (real_fit (hf j)).1 (qq i j)
  obtain ⟨s,box,mass,bound⟩ := VegaMixture.exists_half_of_ordered_pairs (R := Unit)
    FlatVega.graph w w0 w1 (fun i => atomWeight (A i)) (fun _ i => pointWeight (P i))
    (1/25) (fun _ i => (real_fit (hf i)).2.2) (fun _ i => (real_fit (hf i)).2.1) H
  have resolved (i : V) : VegaMixture.mix w (fun r => atomWeight (A r)) i =
      u * atomWeight a i + x * atomWeight b i + y * atomWeight c i := by
    rw [VegaMixture.mix_apply, Fin.sum_univ_three]
    rfl
  apply FlatVega.sparse_half_of_flat
  refine ⟨s, ?_, mass, ?_⟩
  · intro i
    refine ⟨(box i).1, ?_⟩
    simpa only [FlatVega.weights, triangleWeight, Equiv.apply_symm_apply] using
      (box i).2.trans_eq (resolved i)
  · have hq : VegaTransport.form FlatVega.graph s s ≤ 1/25 := by simpa using bound
    change 25 * VegaTransport.form FlatVega.graph s s ≤ 1
    linarith only [hq]

private theorem normalized_middle (c d : Nat) (i : V) :
    atomWeight (.middle c d) i = (atomWeight (.cycle c) i + atomWeight (.cycle d) i)/2 := by
  simp only [atomWeight, numerator, denominator, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem original_coordinates (c d : Nat) (u x y : ℝ) :
    triangleWeight .uniform (.cycle c) (.cycle d) u x y = originalWeight c d u x y := by
  funext v
  cases hc : bit c (FlatVega.flatten v).val <;> cases hd : bit d (FlatVega.flatten v).val <;>
    norm_num [triangleWeight, atomWeight, originalWeight, numerator, denominator, choose, hc, hd] <;> ring

/-- An exact direct or midpoint-split certificate on the two cycle masks, interpreted
on the registered Vega vertex type at all real nonnegative normalized weights. -/
theorem face_sparse_half {c d : Nat} (face : Face c d) (u x y : ℝ)
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) (total : u+x+y=1) :
    SparseHalf (originalWeight c d u x y) := by
  rw [← original_coordinates]
  cases face with
  | direct t => exact triangle_sparse_half t u x y hu hx hy total
  | split l r =>
    by_cases h : y ≤ x
    · have ok := triangle_sparse_half l u (x-y) (2*y) hu (sub_nonneg.mpr h)
        (by linarith only [hy]) (by linarith only [total])
      have e : triangleWeight .uniform (.cycle c) (.middle c d) u (x-y) (2*y) =
          triangleWeight .uniform (.cycle c) (.cycle d) u x y := by
        funext v
        simp only [triangleWeight, normalized_middle]
        ring
      exact e ▸ ok
    · have ok := triangle_sparse_half r u (2*x) (y-x) hu (by linarith only [hx])
        (sub_nonneg.mpr (le_of_not_ge h)) (by linarith only [total])
      have e : triangleWeight .uniform (.middle c d) (.cycle d) u (2*x) (y-x) =
          triangleWeight .uniform (.cycle c) (.cycle d) u x y := by
        funext v
        simp only [triangleWeight, normalized_middle]
        ring
      exact e ▸ ok

end
end VegaFaceHalves.Physical
#print axioms VegaFaceHalves.Physical.triangle_sparse_half
#print axioms VegaFaceHalves.Physical.face_sparse_half
