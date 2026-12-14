import E128SessionB74a.GPath.Capacity
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators

namespace E128SessionB74a.GPath

/-- Evaluate the original kernel's coefficients on the upper triangle. -/
def evalQuad (p : ℕ → ℕ → ℤ) (w : W) : ℝ :=
  ∑ i : Fin 11, ∑ j : Fin 11,
    if i ≤ j then (p i.val j.val : ℝ) * w i * w j else 0

theorem evalQuad_congr (p q : ℕ → ℕ → ℤ) (w : W)
    (hpq : ∀ i j : Fin 11, i ≤ j → p i.val j.val = q i.val j.val) :
    evalQuad p w = evalQuad q w := by
  unfold evalQuad
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · simp only [if_pos hij, hpq i j hij]
  · simp only [if_neg hij]

theorem evalQuad_zero (w : W) :
    evalQuad (fun _ _ => 0) w = 0 := by
  simp [evalQuad]

theorem evalQuad_add (p q : ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => p i j + q i j) w = evalQuad p w + evalQuad q w := by
  unfold evalQuad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · simp only [if_pos hij, Int.cast_add]
    ring
  · simp [hij]

theorem evalQuad_smul (a : ℤ) (p : ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => a * p i j) w = (a : ℝ) * evalQuad p w := by
  unfold evalQuad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · simp only [if_pos hij, Int.cast_mul]
    ring
  · simp [hij]

theorem evalQuad_neg (p : ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => -p i j) w = -evalQuad p w := by
  simpa using evalQuad_smul (-1) p w

theorem evalQuad_sub (p q : ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => p i j - q i j) w = evalQuad p w - evalQuad q w := by
  simp only [sub_eq_add_neg, evalQuad_add, evalQuad_neg]

theorem evalQuad_list_sum {α : Type*} (l : List α)
    (p : α → ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => (l.map (fun a => p a i j)).sum) w =
      (l.map (fun a => evalQuad (p a) w)).sum := by
  induction l with
  | nil => simp [evalQuad]
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, evalQuad_add, ih]

theorem evalQuad_weighted_list_sum {α : Type*} (l : List α)
    (weight : α → ℤ) (p : α → ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => (l.map (fun a => weight a * p a i j)).sum) w =
      (l.map (fun a => (weight a : ℝ) * evalQuad (p a) w)).sum := by
  simp only [evalQuad_list_sum, evalQuad_smul]

theorem evalQuad_weighted_nat_list_sum {α : Type*} (l : List α)
    (weight : α → ℕ) (p : α → ℕ → ℕ → ℤ) (w : W) :
    evalQuad (fun i j => (l.map (fun a => (weight a : ℤ) * p a i j)).sum) w =
      (l.map (fun a => (weight a : ℝ) * evalQuad (p a) w)).sum := by
  simpa using
    evalQuad_weighted_list_sum l (fun a => (weight a : ℤ)) p w

/-- The off-diagonal coefficient contains both orientations exactly once. -/
theorem evalQuad_pairCoeff (f g : ℕ → ℤ) (w : W) :
    evalQuad (GPathKernel.pairCoeff f g) w = evalForm f w * evalForm g w := by
  classical
  let a : Fin 11 → Fin 11 → ℝ :=
    fun i j => ((f i.val : ℝ) * w i) * ((g j.val : ℝ) * w j)
  have hterm (i j : Fin 11) :
      (if i ≤ j then
        (GPathKernel.pairCoeff f g i.val j.val : ℝ) * w i * w j else 0) =
      (if i ≤ j then a i j else 0) + (if i < j then a j i else 0) := by
    by_cases heq : i = j
    · subst j
      simp [GPathKernel.pairCoeff, a]
      ring
    · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
      by_cases hij : i ≤ j
      · have hlt : i < j := (lt_or_eq_of_le hij).resolve_right heq
        simp [GPathKernel.pairCoeff, hval, hij, hlt, a]
        ring
      · have hnlt : ¬i < j := fun h => hij (le_of_lt h)
        simp [hij, hnlt]
  calc
    evalQuad (GPathKernel.pairCoeff f g) w =
        (∑ i : Fin 11, ∑ j : Fin 11, if i ≤ j then a i j else 0) +
        (∑ i : Fin 11, ∑ j : Fin 11, if i < j then a j i else 0) := by
      unfold evalQuad
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin 11, ∑ j : Fin 11, if i ≤ j then a i j else 0) +
        (∑ i : Fin 11, ∑ j : Fin 11, if j < i then a i j else 0) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ i : Fin 11, ∑ j : Fin 11, a i j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i ≤ j
      · have hji : ¬j < i := not_lt_of_ge hij
        simp [hij, hji]
      · have hji : j < i := lt_of_not_ge hij
        simp [hij, hji]
    _ = evalForm f w * evalForm g w := by
      simp only [evalForm, a, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem evalQuad_mass_sq (w : W) :
    evalQuad (fun i j => if i = j then 1 else 2) w =
      (∑ i : Fin 11, w i) ^ 2 := by
  have hcoeff : GPathKernel.pairCoeff (fun _ => 1) (fun _ => 1) =
      (fun i j => if i = j then 1 else 2) := by
    funext i j
    simp [GPathKernel.pairCoeff]
  rw [← hcoeff, evalQuad_pairCoeff]
  simp [evalForm, pow_two]

theorem evalQuad_scaled_mass_sq (a : ℤ) (w : W) :
    evalQuad (fun i j => a * (if i = j then 1 else 2)) w =
      (a : ℝ) * (∑ i : Fin 11, w i) ^ 2 := by
  rw [evalQuad_smul, evalQuad_mass_sq]

theorem evalQuad_pairCoeff_nonneg (f g : ℕ → ℤ) (w : W)
    (hf : 0 ≤ evalForm f w) (hg : 0 ≤ evalForm g w) :
    0 ≤ evalQuad (GPathKernel.pairCoeff f g) w := by
  rw [evalQuad_pairCoeff]
  exact mul_nonneg hf hg

theorem evalQuad_mono (p q : ℕ → ℕ → ℤ) (w : W)
    (hw : ∀ i, 0 ≤ w i)
    (hpq : ∀ i j : Fin 11, i ≤ j → p i.val j.val ≤ q i.val j.val) :
    evalQuad p w ≤ evalQuad q w := by
  unfold evalQuad
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i ≤ j
  · simp only [if_pos hij]
    have hc : (p i.val j.val : ℝ) ≤ (q i.val j.val : ℝ) :=
      Int.cast_le.mpr (hpq i j hij)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (hw i)) (hw j)
  · simp only [if_neg hij, le_refl]

theorem evalQuad_nonneg (p : ℕ → ℕ → ℤ) (w : W)
    (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i j : Fin 11, i ≤ j → 0 ≤ p i.val j.val) :
    0 ≤ evalQuad p w := by
  have h := evalQuad_mono (fun _ _ => 0) p w hw hp
  simpa only [evalQuad_zero] using h

theorem evalQuad_twiceEnergy (a : GPathKernel.Action) (w : W) :
    evalQuad (GPathKernel.twiceEnergy a) w =
      (GPathKernel.edges.map (fun e =>
        evalForm (GPathKernel.taken a e.1) w *
          evalForm (GPathKernel.taken a e.2) w)).sum := by
  change evalQuad (fun i j =>
      (GPathKernel.edges.map (fun e =>
        GPathKernel.pairCoeff (GPathKernel.taken a e.1)
          (GPathKernel.taken a e.2) i j)).sum) w = _
  rw [evalQuad_list_sum]
  simp only [evalQuad_pairCoeff]

end E128SessionB74a.GPath
