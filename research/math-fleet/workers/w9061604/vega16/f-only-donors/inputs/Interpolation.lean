import Mathlib

/-! Convex interpolation of finite weighted half-selectors. All graph costs
count ordered edges. Each policy chooses a half at every simplex vertex. -/
namespace W160Interpolation
open scoped BigOperators
variable {X I P : Type*} [Fintype X] [Fintype I] [Fintype P]

noncomputable def mix (a : I → ℝ) (f : I → X → ℝ) (x : X) : ℝ := ∑ i, a i * f i x

noncomputable def edge (R : X → X → Prop) [DecidableRel R] (f g : X → ℝ) : ℝ :=
  ∑ x, ∑ y, if R x y then f x * g y else 0

theorem mix_sum (a : I → ℝ) (f : I → X → ℝ) :
    (∑ x, mix a f x) = ∑ i, a i * (∑ x, f i x) := by
  unfold mix
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem edge_mix_right (R : X → X → Prop) [DecidableRel R]
    (a : I → ℝ) (f : X → ℝ) (g : I → X → ℝ) :
    edge R f (mix a g) = ∑ i, a i * edge R f (g i) := by
  have term (x y : X) : (if R x y then f x * mix a g y else 0) =
      ∑ i, a i * (if R x y then f x * g i y else 0) := by
    by_cases h : R x y
    · simp only [if_pos h, mix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [h]
  unfold edge
  simp_rw [term]
  calc
    _ = ∑ x, ∑ i, ∑ y, a i * (if R x y then f x * g i y else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, a i * (if R x y then f x * g i y else 0) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

theorem edge_mix_left (R : X → X → Prop) [DecidableRel R]
    (a : I → ℝ) (f : I → X → ℝ) (g : X → ℝ) :
    edge R (mix a f) g = ∑ i, a i * edge R (f i) g := by
  have term (x y : X) : (if R x y then mix a f x * g y else 0) =
      ∑ i, a i * (if R x y then f i x * g y else 0) := by
    by_cases h : R x y
    · simp only [if_pos h, mix, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [h]
  unfold edge
  simp_rw [term]
  calc
    _ = ∑ x, ∑ i, ∑ y, a i * (if R x y then f i x * g y else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, a i * (if R x y then f i x * g y else 0) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

theorem simplex_half [Nonempty P] (R : X → X → Prop) [DecidableRel R]
    (weights : I → X → ℝ) (sel : P → I → X → ℝ)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (b : P → ℝ) (hb : ∀ p, 0 < b p) (hbsum : (∑ p, b p) = 1)
    (hcap : ∀ p i x, 0 ≤ sel p i x ∧ sel p i x ≤ weights i x)
    (hhalf : ∀ p i, (∑ x, sel p i x) = 1/2)
    (hcross : ∀ i j, (∑ p, b p * edge R (sel p i) (sel p j)) ≤ 1/25) :
    ∃ t : X → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ mix a weights x) ∧
      (∑ x, t x) = 1/2 ∧ edge R t t ≤ 1/25 := by
  let t (p : P) := mix a (sel p)
  have expansion (p : P) : edge R (t p) (t p) =
      ∑ i, ∑ j, a i * a j * edge R (sel p i) (sel p j) := by
    dsimp only [t]
    rw [edge_mix_left]
    simp_rw [edge_mix_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have mean : (∑ p, b p * edge R (t p) (t p)) ≤ 1/25 := by
    calc
      _ = ∑ p, ∑ i, ∑ j, a i * a j * (b p * edge R (sel p i) (sel p j)) := by
        simp_rw [expansion, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ p, ∑ j, a i * a j * (b p * edge R (sel p i) (sel p j)) := Finset.sum_comm
      _ = ∑ i, ∑ j, a i * a j * (∑ p, b p * edge R (sel p i) (sel p j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, a i * a j * (1/25) := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcross i j) (mul_nonneg (ha i) (ha j))
      _ = 1/25 := by
        have hinner (i : I) : (∑ j, a i * a j * (1/25)) = a i * (1/25) := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hasum, one_mul]
        simp_rw [hinner]
        rw [← Finset.sum_mul, hasum, one_mul]
  obtain ⟨p,hp⟩ : ∃ p, edge R (t p) (t p) ≤ 1/25 := by
    by_contra! h
    have hh : (∑ p, b p * (1/25)) < ∑ p, b p * edge R (t p) (t p) := by
      apply Finset.sum_lt_sum
      · intro p _
        exact (mul_lt_mul_of_pos_left (h p) (hb p)).le
      · obtain ⟨p⟩ := ‹Nonempty P›
        exact ⟨p, Finset.mem_univ _, mul_lt_mul_of_pos_left (h p) (hb p)⟩
    rw [← Finset.sum_mul, hbsum, one_mul] at hh
    exact (not_lt_of_ge mean) hh
  refine ⟨t p, ?_, ?_, hp⟩
  · intro x
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (hcap p i x).1),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap p i x).2 (ha i)⟩
  · change (∑ x, mix a (sel p) x) = 1/2
    rw [mix_sum]
    simp_rw [hhalf]
    rw [← Finset.sum_mul, hasum, one_mul]

end W160Interpolation
