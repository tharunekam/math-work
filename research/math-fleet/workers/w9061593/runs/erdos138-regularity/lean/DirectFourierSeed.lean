import CommonFrequencyDomain

namespace E138Regularity.Higher

open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- The exact cube identity leaves a quadratic-energy family after fixing
all but two of the original directions. -/
theorem cube_as_mean_quadratic {K : Type*} [Field K] [Fintype K] (n : ℕ)
    (f : K → ℝ) :
    (𝔼 x : K, 𝔼 h : Fin (n+3) → K,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) =
    𝔼 t : Fin (n+1) → K, quadraticEnergy (multiDerivative f t) := by
  classical
  rw [cube_as_cubic]
  let F (t : Fin (n+1) → K) := quadraticEnergy (multiDerivative f t)
  have split : (𝔼 t, F t) = 𝔼 a : K, 𝔼 u : Fin n → K, F (Fin.cons a u) := by
    calc
      _ = 𝔼 e : K × (Fin n → K), F (Fin.cons e.1 e.2) :=
        (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => K) _ _
          (fun _ => rfl)).symm
      _ = _ := by
        simpa only [univ_product_univ] using
          (expect_product' (univ : Finset K) (univ : Finset (Fin n → K))
            (fun a u => F (Fin.cons a u)))
  change (𝔼 u : Fin n → K, cubicEnergy (multiDerivative f u)) = 𝔼 t, F t
  calc
    _ = 𝔼 u : Fin n → K, 𝔼 a : K, F (Fin.cons a u) := by
      apply expect_congr rfl
      intro u _
      rw [cubicEnergy_eq_derivative]
      apply expect_congr rfl
      intro a _
      have eq : multiDerivative f (Fin.cons a u) = derivative (multiDerivative f u) a :=
        funext (multiDerivative_cons_eq f u a)
      simp only [F, eq]
    _ = 𝔼 a : K, 𝔼 u : Fin n → K, F (Fin.cons a u) := expect_comm _ _ _
    _ = _ := split.symm

/-- Choose one true squared Fourier amplitude at each good tuple.
The same threshold lower-bounds the fraction of all direction tuples. -/
theorem cube_direct_frequency_seed {K : Type*} [Field K] [Fintype K]
    (n : ℕ) (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) {α : ℝ} (ha : 0 ≤ α)
    (hE : α ≤ 𝔼 x : K, 𝔼 h : Fin (n+3) → K,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ (ξ : (Fin (n+1) → K) → AddChar K ℂ) (A : Finset (Fin (n+1) → K)),
      α/2 * (Fintype.card (Fin (n+1) → K) : ℝ) ≤ A.card ∧
      ∀ t ∈ A, α/2 ≤ Complex.normSq
        (fourierCoeff (fun x => (multiDerivative f t x : ℂ)) (ξ t)) := by
  classical
  let q (t : Fin (n+1) → K) := quadraticEnergy (multiDerivative f t)
  let A : Finset (Fin (n+1) → K) := univ.filter (fun t => α/2 ≤ q t)
  have hm (t : Fin (n+1) → K) : t ∈ A ↔ α/2 ≤ q t := by simp [A]
  have bound (t : Fin (n+1) → K) :
      q t ≤ α/2 + (if t ∈ A then (1:ℝ) else 0) := by
    by_cases hit : t ∈ A
    · rw [if_pos hit]
      have h := quadraticEnergy_le_one (multiDerivative f t) (derivative_bound f hf t)
      dsimp [q]
      linarith
    · rw [if_neg hit, add_zero]
      exact (lt_of_not_ge (fun h => hit ((hm t).2 h))).le
  have av := Finset.expect_le_expect (s := Finset.univ) (fun t _ => bound t)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at av
  rw [cube_as_mean_quadratic] at hE
  have total : α/2 ≤ 𝔼 t, (if t ∈ A then (1:ℝ) else 0) := by
    change α ≤ 𝔼 t, q t at hE
    linarith
  rw [Fintype.expect_eq_sum_div_card] at total
  have mass : α/2 ≤ (A.card : ℝ) / (Fintype.card (Fin (n+1) → K) : ℝ) := by
    simpa [Finset.sum_boole] using total
  have pick (t : Fin (n+1) → K) : ∃ χ : AddChar K ℂ, t ∈ A →
      α/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f t x : ℂ)) χ) := by
    by_cases hit : t ∈ A
    · obtain ⟨χ, hχ⟩ := quadratic_inverse (multiDerivative f t)
        (derivative_bound f hf t) (α/2) ((hm t).1 hit)
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨0, fun h => (hit h).elim⟩
  choose ξ hξ using pick
  exact ⟨ξ, A, (le_div_iff₀ (by exact_mod_cast Fintype.card_pos :
    (0 : ℝ) < Fintype.card (Fin (n+1) → K))).mp mass, hξ⟩

end E138Regularity.Higher
