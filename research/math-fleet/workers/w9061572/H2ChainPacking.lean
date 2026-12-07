import Mathlib

namespace Erdos13WitnessChains

open Finset

def Admissible (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ y : Fin r → ℕ, (∀ i, y i ∈ A) → (∀ i, a < y i) →
    ¬ a ∣ ∑ i, y i

/-- Any offset occurring at both heights excludes its double. -/
theorem no_double_offset {r b : ℕ} {A D : Finset ℕ}
    (free : Admissible r A) (low : ∀ x ∈ D, b + x ∈ A)
    (up : ∀ x ∈ D, 2*b + x ∈ A)
    {x : ℕ} (hx : x ∈ D) (positive : 0 < x) : 2*x ∉ D := by
  intro h2
  apply free (b+x) (low x hx) (fun _ => 2*b+2*x) (fun _ => up _ h2)
    (fun _ => by omega)
  exact Finset.dvd_sum (fun _ _ => ⟨2, by omega⟩)

/-- Lifting an offending sum of offsets to two physical rows preserves its quotient. -/
theorem two_height_slice {r b t : ℕ} {A D : Finset ℕ}
    (free : Admissible r A) (low : ∀ x ∈ D, b+x ∈ A)
    (up : ∀ x ∈ D, 2*b+x ∈ A) : Admissible r (D.filter (fun x => t < 2*x ∧ x ≤ t)) := by
  classical
  intro x hxs y hys big dvd
  have hx := Finset.mem_filter.mp hxs
  have hy (i : Fin r) := Finset.mem_filter.mp (hys i)
  have xp : 0 < x := by omega
  obtain ⟨k,hk⟩ := dvd
  have low_sum : r*x ≤ ∑ i, y i := by
    calc
      r*x = ∑ _ : Fin r, x := by simp
      _ ≤ ∑ i, y i := Finset.sum_le_sum (fun i _ => (big i).le)
  have up_sum : ∑ i, y i ≤ r*(2*x) := by
    calc
      ∑ i, y i ≤ ∑ _ : Fin r, 2*x := by
        apply Finset.sum_le_sum
        intro i _
        have h := (hy i).2.2
        omega
      _ = r*(2*x) := by simp
  have k_low : r ≤ k := by
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_left bad xp
    nlinarith only [h, low_sum, hk]
  have k_high : k ≤ 2*r := by
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_left bad xp
    nlinarith only [h, up_sum, hk]
  obtain ⟨S, _, cardS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin r))) (n := k-r) (by simpa using (show k-r ≤ r by omega))
  have extra_sum : (∑ i : Fin r, if i ∈ S then b else 0) = S.card*b := by
    rw [← Finset.sum_filter]
    simp
  let z : Fin r → ℕ := fun i => b+y i+(if i ∈ S then b else 0)
  have inA (i : Fin r) : z i ∈ A := by
    by_cases hi : i ∈ S
    · have h := up _ (hy i).1
      simpa [z,hi,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · simpa [z,hi] using low _ (hy i).1
  apply free (b+x) (low x hx.1) z inA
  · intro i
    dsimp [z]
    have gt := big i
    split <;> omega
  · refine ⟨k, ?_⟩
    have eqn : r+(k-r)=k := by omega
    have scale := congrArg (fun v : ℕ => v*b) eqn
    simp only [z,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,extra_sum,cardS,hk]
    nlinarith only [scale]

/-- The six-slice estimate for the borderline arity three, with ceiling errors kept separate. -/
theorem six_slices_three {m C D d₀ d₁ d₂ d₃ d₄ d₅ h₀ h₁ h₂ h₃ h₄ h₅ : ℕ}
    (s₀ : 4*d₀+h₀ ≤ 256*m+C) (s₁ : 4*d₁+h₁ ≤ 128*m+C)
    (s₂ : 4*d₂+h₂ ≤ 64*m+C) (s₃ : 4*d₃+h₃ ≤ 32*m+C)
    (s₄ : 4*d₄+h₄ ≤ 16*m+C) (s₅ : 4*d₅+h₅ ≤ 8*m+C)
    (p₀ : 32*m ≤ h₀+h₁) (p₁ : 8*m ≤ h₂+h₃) (p₂ : 2*m ≤ h₄+h₅)
    (cover : D ≤ d₀+d₁+d₂+d₃+d₄+d₅+4*m) :
    512*D ≤ 239*(256*m)+768*C := by omega

theorem six_slices_large {u C D d₀ d₁ d₂ d₃ d₄ d₅ : ℕ}
    (s₀ : 5*d₀ ≤ 64*u+C) (s₁ : 5*d₁ ≤ 32*u+C)
    (s₂ : 5*d₂ ≤ 16*u+C) (s₃ : 5*d₃ ≤ 8*u+C)
    (s₄ : 5*d₄ ≤ 4*u+C) (s₅ : 5*d₅ ≤ 2*u+C)
    (cover : D ≤ d₀+d₁+d₂+d₃+d₄+d₅+u) :
    512*D ≤ 239*(64*u)+768*C := by omega

end Erdos13WitnessChains
