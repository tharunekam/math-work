import Mathlib

open Filter
open scoped Topology BigOperators Classical

namespace W57.CoordinateBend

/-- Every integer coordinate is bent into a zigzag of alternating unit-step velocities. -/
noncomputable def place {m : ℕ} (u : Fin m → ℂ) (a : Fin m → ℤ) (t : ℝ) : ℂ :=
  ∑ j, ((a j : ℂ)+(t:ℂ)*((a j%2 : ℤ):ℂ)*Complex.I)*u j

/-- The labels differ in only one coordinate, by a displacement of absolute value n. -/
def Axial {m : ℕ} (a b : Fin m → ℤ) (n : ℕ) : Prop :=
  ∃ i, (∀ j, j≠i → a j=b j) ∧ (a i-b i).natAbs=n

private lemma axial_sub {m : ℕ} (u : Fin m → ℂ) (a b : Fin m → ℤ) (t : ℝ)
    {i : Fin m} (he : ∀ j, j≠i → a j=b j) :
    place u a t-place u b t =
      (((a i-b i:ℤ):ℂ)+(t:ℂ)*(((a i%2-b i%2:ℤ):ℂ))*Complex.I)*u i := by
  unfold place
  rw [← Finset.sum_sub_distrib]
  trans (((a i:ℂ)+(t:ℂ)*((a i%2:ℤ):ℂ)*Complex.I)*u i-
    ((b i:ℂ)+(t:ℂ)*((b i%2:ℤ):ℂ)*Complex.I)*u i)
  · apply Finset.sum_eq_single i
    · intro j _ hj
      rw [he j hj,sub_self]
    · simp
  · push_cast
    ring

private lemma axial_sq {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖=1)
    (a b : Fin m → ℤ) (t : ℝ) {i : Fin m} (he : ∀ j, j≠i → a j=b j) :
    Complex.normSq (place u a t-place u b t) =
      ((a i-b i:ℤ):ℝ)^2+t^2*((a i%2-b i%2:ℤ):ℝ)^2 := by
  rw [axial_sub u a b t he,Complex.normSq_mul,Complex.normSq_eq_norm_sq (u i),hu i,one_pow,mul_one]
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

private lemma natAbs_sq (z : ℤ) : (z:ℝ)^2=(z.natAbs:ℝ)^2 := by
  cases z with
  | ofNat n => rfl
  | negSucc n => simp [Int.natAbs,Int.cast_negSucc] <;> ring

theorem unit_sq {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖=1)
    {a b : Fin m → ℤ} (h : Axial a b 1) (t : ℝ) :
    Complex.normSq (place u a t-place u b t)=1+t^2 := by
  obtain ⟨i,he,hi⟩ := h
  rw [axial_sq u hu a b t he,natAbs_sq,hi]
  have hc : a i-b i=1 ∨ a i-b i= -1 := by omega
  have hp : a i%2-b i%2=1 ∨ a i%2-b i%2= -1 := by omega
  rcases hp with h|h <;> rw [h] <;> norm_num

theorem axial_sq_lt {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖=1)
    {a b : Fin m → ℤ} {D : ℕ} (hD : 1<D) (h : Axial a b D) {t : ℝ} (ht : t≠0) :
    Complex.normSq (place u a t-place u b t)<(D:ℝ)^2*(1+t^2) := by
  obtain ⟨i,he,hi⟩ := h
  rw [axial_sq u hu a b t he,natAbs_sq,hi]
  have hp : a i%2-b i%2= -1 ∨ a i%2-b i%2=0 ∨ a i%2-b i%2=1 := by omega
  have hd : (1:ℝ) < D := by exact_mod_cast hD
  have hd2 : (1:ℝ)<(D:ℝ)^2 := by nlinarith [sq_nonneg ((D:ℝ)-1)]
  have hh := mul_lt_mul_of_pos_right hd2 (sq_pos_of_ne_zero ht)
  rcases hp with h|h|h <;> rw [h] <;> push_cast <;> nlinarith [sq_nonneg t]

#print axioms unit_sq
#print axioms axial_sq_lt

end W57.CoordinateBend
