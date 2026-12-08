import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace E1052.AffineChain

/-- Two different factors cannot both use a prime that occurs only once. -/
theorem unique_product_supplier {p product a b : ℕ} (simple : ¬ p * p ∣ product)
    (pair : a * b ∣ product) (first : p ∣ a) (second : p ∣ b) : False :=
  simple ((Nat.mul_dvd_mul first second).trans pair)

theorem unique_supplier {ι : Type*} {p product : ℕ} (weight : ι → ℕ)
    (simple : ¬ p * p ∣ product)
    (pair : ∀ i j, i ≠ j → weight i * weight j ∣ product)
    {i j : ι} (hi : p ∣ weight i) (hj : p ∣ weight j) : i = j := by
  by_contra different
  exact unique_product_supplier simple (pair i j different) hi hj

noncomputable def successor (edge : ℕ → ℕ → Prop) (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ y, edge x y then h.choose else 0

theorem successor_eq {edge : ℕ → ℕ → Prop}
    (unique : ∀ x u v, edge x u → edge x v → u = v)
    {x y : ℕ} (xy : edge x y) : successor edge x = y := by
  classical
  have existsNext : ∃ z, edge x z := ⟨y, xy⟩
  simp only [successor, dif_pos existsNext]
  exact unique x _ y existsNext.choose_spec xy

def walk (next : ℕ → ℕ) (root : ℕ) : ℕ → ℕ
  | 0 => root
  | k + 1 => next (walk next root k)

/-- Every vertex with a decreasing predecessor lies on the unique rooted chain. -/
theorem one_chain (member : ℕ → Prop) (edge : ℕ → ℕ → Prop) (root : ℕ)
    (unique : ∀ x u v, edge x u → edge x v → u = v)
    (predecessor : ∀ x, member x → x ≠ root →
      ∃ y, member y ∧ y < x ∧ edge y x) :
    ∀ x, member x → ∃ k ≤ x, walk (successor edge) root k = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x smaller =>
    intro hx
    by_cases base : x = root
    · exact ⟨0, Nat.zero_le _, base.symm⟩
    · obtain ⟨y, hy, less, edgeYX⟩ := predecessor x hx base
      obtain ⟨k, bound, endpoint⟩ := smaller y less hy
      refine ⟨k + 1, by omega, ?_⟩
      change successor edge (walk (successor edge) root k) = x
      rw [endpoint]
      exact successor_eq unique edgeYX

theorem successor_affine (m a c r : ℕ) :
    m * (a * r - c) - 1 = (m * a) * r - (m * c + 1) := by
  simp only [Nat.mul_sub_left_distrib, Nat.sub_sub, Nat.mul_assoc]

theorem successor_increases {x m : ℕ} (hx : 2 ≤ x) (hm : 2 ≤ m) :
    x < m * x - 1 := by
  have bound := Nat.mul_le_mul_right x hm
  omega

end E1052.AffineChain
