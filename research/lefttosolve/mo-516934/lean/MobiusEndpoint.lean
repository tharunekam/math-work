import Mathlib

open scoped BigOperators

namespace MO516934

/-- A PSD kernel tested on lists; repetitions are allowed. -/
def OnFiniteListsPSD {α : Type*} (K : α → α → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → α) (x : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, x i * K (t i) (t j) * x j

/-- The one-prime signed valuation kernel for the Möbius data. -/
def valuationMoment (a : ℝ) (r s : ℤ) : ℝ :=
  if r = s then 1 else if r + 1 = s ∨ s + 1 = r then -a else 0

private def spike (r z : ℤ) : ℝ := if z = r then 1 else 0

private theorem spike_inner (S : Finset ℤ) (r s : ℤ) (hr : r ∈ S) :
    (∑ z ∈ S, spike r z * spike s z) = if r = s then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem r hr]
  · simp [spike]
  · intro z _ hzr
    simp [spike, hzr]

/-- A finite Gram sum stays nonnegative after arbitrary real weights. -/
private theorem gram_form_nonneg {ι ζ : Type*} [Fintype ι]
    (S : Finset ζ) (f : ι → ζ → ℝ) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * (∑ z ∈ S, f i z * f j z) * x j := by
  classical
  have e (i j : ι) : x i * (∑ z ∈ S, f i z * f j z) * x j =
      ∑ z ∈ S, (x i * f i z) * (x j * f j z) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp_rw [e]
  have commute (i : ι) :
      (∑ j, ∑ z ∈ S, (x i * f i z) * (x j * f j z)) =
        ∑ z ∈ S, ∑ j, (x i * f i z) * (x j * f j z) := Finset.sum_comm
  simp_rw [commute]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro z _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_self_nonneg _

theorem valuationMoment_psd (a : ℝ) (ha : 0 ≤ a) (hh : a ≤ 1 / 2) :
    OnFiniteListsPSD (valuationMoment a) := by
  classical
  intro n t x
  let S : Finset ℤ := Finset.univ.image t ∪ Finset.univ.image (fun i => t i + 1)
  have hm (i : Fin n) : t i ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hs (i : Fin n) : t i + 1 ∈ S := by
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let F (i : Fin n) (z : ℤ) := spike (t i) z
  let G (i : Fin n) (z : ℤ) := spike (t i) z - spike (t i + 1) z
  let K (i j : Fin n) := ∑ z ∈ S, F i z * F j z
  let V (i j : Fin n) := ∑ z ∈ S, G i z * G j z
  have repr (i j : Fin n) :
      valuationMoment a (t i) (t j) = (1 - 2 * a) * K i j + a * V i j := by
    dsimp only [K, V, F, G]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, spike_inner S (t i) _ (hm i),
      spike_inner S (t i + 1) _ (hs i)]
    unfold valuationMoment
    split_ifs <;> first | omega | ring
  have point (i j : Fin n) :
      x i * valuationMoment a (t i) (t j) * x j =
        (1 - 2 * a) * (x i * K i j * x j) + a * (x i * V i j * x j) := by
    rw [repr]
    ring
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg
    (mul_nonneg (by linarith) (gram_form_nonneg S F x))
    (mul_nonneg ha (gram_form_nonneg S G x))

private def boxMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, valuationMoment a (i : ℤ) (j : ℤ)

private theorem valuationMoment_symm (a : ℝ) (r s : ℤ) :
    valuationMoment a r s = valuationMoment a s r := by
  unfold valuationMoment
  split_ifs <;> first | omega | rfl

private theorem last_column (a : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), valuationMoment a (i : ℤ) ((n + 1 : ℕ) : ℤ)) = -a := by
  have hn : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem n hn]
  · unfold valuationMoment
    split_ifs <;> first | omega | rfl
  · intro i hi hin
    have lt := Finset.mem_range.mp hi
    unfold valuationMoment
    split_ifs <;> first | omega | rfl

private theorem boxMoment_step (a : ℝ) (n : ℕ) :
    boxMoment a (n + 1) = boxMoment a n +
      (∑ i ∈ Finset.range n, valuationMoment a (i : ℤ) (n : ℤ)) +
      (∑ j ∈ Finset.range n, valuationMoment a (n : ℤ) (j : ℤ)) + 1 := by
  simp [boxMoment, Finset.sum_range_succ, Finset.sum_add_distrib,
    valuationMoment, add_assoc, add_left_comm, add_comm]

private theorem boxMoment_formula (a : ℝ) (n : ℕ) :
    boxMoment a (n + 1) = (n : ℝ) + 1 - 2 * a * n := by
  induction n with
  | zero => simp [boxMoment, valuationMoment]
  | succ n ih =>
    have hr : (∑ j ∈ Finset.range (n + 1),
        valuationMoment a ((n + 1 : ℕ) : ℤ) (j : ℤ)) = -a := by
      calc
        _ = ∑ j ∈ Finset.range (n + 1), valuationMoment a (j : ℤ) ((n + 1 : ℕ) : ℤ) := by
          apply Finset.sum_congr rfl
          intro j _
          exact valuationMoment_symm _ _ _
        _ = _ := last_column a n
    rw [boxMoment_step, ih, last_column, hr]
    push_cast
    ring

private theorem box_nonneg_of_psd (a : ℝ) (h : OnFiniteListsPSD (valuationMoment a)) (n : ℕ) :
    0 ≤ boxMoment a n := by
  have hp := h n (fun i => (i.val : ℤ)) (fun _ => 1)
  simp only [one_mul, mul_one] at hp
  have he :
      (∑ i : Fin n, ∑ j : Fin n, valuationMoment a (i.val : ℤ) (j.val : ℤ)) =
        boxMoment a n := by
    calc
      _ = ∑ i : Fin n, ∑ j ∈ Finset.range n, valuationMoment a (i.val : ℤ) (j : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ => valuationMoment a (i.val : ℤ) (j : ℤ)) n
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun i : ℕ => ∑ j ∈ Finset.range n, valuationMoment a (i : ℤ) (j : ℤ)) n
  rwa [he] at hp

/-- The single-prime moment test is valid for every finite list of integer
valuations exactly up to the endpoint 1/2, for a nonnegative parameter. -/
theorem valuationMoment_psd_iff (a : ℝ) (ha : 0 ≤ a) :
    OnFiniteListsPSD (valuationMoment a) ↔ a ≤ 1 / 2 := by
  constructor
  · intro hp
    by_contra! hg
    have hpos : 0 < 2 * a - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * a - 1))
    have hlarge : 1 < (n : ℝ) * (2 * a - 1) := (div_lt_iff₀ hpos).mp hn
    have hbox := box_nonneg_of_psd a hp (n + 1)
    rw [boxMoment_formula] at hbox
    linarith
  · exact valuationMoment_psd a ha

end MO516934
