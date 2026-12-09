import Statement

/-! A divisibility chain may repeat a value. Grouping the test coefficients at
each distinct value gives precisely the quadratic form of its strict chain. -/

namespace MO516934

open scoped BigOperators

private noncomputable def fiberWeight {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (a : κ) : ℝ :=
  ∑ i, if f i = a then x i else 0

private theorem fiberWeight_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (g : κ → ℝ) :
    (∑ a, fiberWeight f x a * g a) = ∑ i, x i * g (f i) := by
  unfold fiberWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

private theorem groupQuadraticForm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (F : κ → κ → ℝ) :
    (∑ a, ∑ b, fiberWeight f x a * F a b * fiberWeight f x b) =
      ∑ i, ∑ j, x i * F (f i) (f j) * x j := by
  have right (g : κ → ℝ) :
      (∑ a, g a * fiberWeight f x a) = ∑ i, g (f i) * x i := by
    simpa only [mul_comm] using fiberWeight_sum f x g
  calc
    (∑ a, ∑ b, fiberWeight f x a * F a b * fiberWeight f x b) =
        ∑ a, fiberWeight f x a * ∑ b, F a b * fiberWeight f x b := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ a, fiberWeight f x a * ∑ j, F a (f j) * x j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [right (F a)]
    _ = ∑ i, x i * ∑ j, F (f i) (f j) * x j :=
      fiberWeight_sum f x (fun a => ∑ j, F a (f j) * x j)
    _ = ∑ i, ∑ j, x i * F (f i) (f j) * x j := by
      simp only [Finset.mul_sum, mul_assoc]

/-- Positivity for strict chains implies the original test with arbitrary
repetitions. With positive integer entries, the oriented divisibility
condition already implies monotonicity in the usual order. -/
theorem chainPSD_with_repetitions {c : ℕ → ℝ} (hc : DivisibilityChainPSD c)
    (n : ℕ) (k : Fin n → ℕ) (hpos : ∀ i, 0 < k i)
    (hdiv : ∀ i j, i ≤ j → k i ∣ k j) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j := by
  classical
  let s := Finset.univ.image k
  let e : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let a (i : Fin s.card) : ℕ := (e i).val
  have increasing : StrictMono a := fun i j h => e.strictMono h
  have representative (i : Fin s.card) : ∃ u, k u = a i := by
    have hm : a i ∈ Finset.univ.image k := (e i).property
    obtain ⟨u, _, h⟩ := Finset.mem_image.mp hm
    exact ⟨u, h⟩
  have positive (i : Fin s.card) : 0 < a i := by
    obtain ⟨u, hu⟩ := representative i
    rw [← hu]
    exact hpos u
  have monotone : Monotone k := fun i j h => Nat.le_of_dvd (hpos j) (hdiv i j h)
  have divides (i j : Fin s.card) (hij : i ≤ j) : a i ∣ a j := by
    rcases eq_or_lt_of_le hij with h | h
    · subst j
      exact dvd_refl _
    obtain ⟨u, hu⟩ := representative i
    obtain ⟨v, hv⟩ := representative j
    have huv : u ≤ v := by
      by_contra! hrev
      have hle := monotone hrev.le
      rw [hu, hv] at hle
      exact (not_le_of_gt (increasing h)) hle
    rw [← hu, ← hv]
    exact hdiv u v huv
  let f (i : Fin n) : Fin s.card :=
    e.symm ⟨k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have recover (i : Fin n) : a (f i) = k i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let F (i j : Fin s.card) := c (max (a i) (a j) / min (a i) (a j))
  have h : 0 ≤ ∑ i, ∑ j, fiberWeight f x i * F i j * fiberWeight f x j :=
    hc s.card a positive increasing divides (fiberWeight f x)
  rw [groupQuadraticForm f x F] at h
  simpa only [F, recover] using h

end MO516934
