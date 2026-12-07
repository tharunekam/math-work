import Mathlib

namespace Erdos13Exact649

open Finset

def exampleSet : Finset ℕ := {326, 327, 329, 335, 377, 587}

private theorem block_sum {p a : ℕ} (hp : p ∣ a) (b : Fin 649 → ℕ) (c : ℕ)
    (hc : ∀ i, (b i : ZMod p) = (c : ZMod p)) (hn : ((649 : ZMod p) * (c : ZMod p)) ≠ 0) :
    ¬ a ∣ ∑ i, b i := by
  intro divides
  have hz : ((∑ i, b i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = 649 * (c : ZMod p) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin 649, (c : ZMod p) := Finset.sum_congr rfl (fun i _ => hc i)
      _ = _ := by simp [nsmul_eq_mul]
  exact hn (he.symm.trans hz)

theorem example_admissible :
    ∀ a ∈ exampleSet, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ exampleSet) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt
  have step (p c : ℕ) (hp : p ∣ a)
      (matchRes : ∀ x ∈ exampleSet, a < x → (x : ZMod p) = (c : ZMod p))
      (hn : ((649 : ZMod p) * (c : ZMod p)) ≠ 0) : ¬ a ∣ ∑ i, b i :=
    block_sum hp b c (fun i => matchRes (b i) (hmem i) (hgt i)) hn
  simp only [exampleSet, mem_insert, mem_singleton] at ha
  rcases ha with ha | ha | ha | ha | ha | ha <;> subst a
  all_goals first
    | apply step 2 1 (by decide) ?_ (by decide)
    | apply step 3 2 (by decide) ?_ (by decide)
    | apply step 5 2 (by decide) ?_ (by decide)
    | apply step 7 6 (by decide) ?_ (by decide)
    | apply step 13 2 (by decide) ?_ (by decide)
    | intro _; have last := hgt 0; have member := hmem 0;
      simp only [exampleSet, mem_insert, mem_singleton] at member; omega
  all_goals
    intro x hx above
    simp only [exampleSet, mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> subst x <;> first | omega | decide

theorem error_at_649 (C : ℕ)
    (bound : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (650*m) →
      (∀ a ∈ A, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ A) →
        (∀ i, a < b i) → ¬ a ∣ ∑ i, b i) →
      650*(A.filter (fun x => 650*m < 2*x)).card ≤
        649*m + (Ioc (649*m) (650*m) ∩ A).card + C) : 3251 ≤ C := by
  have sub : exampleSet ⊆ Icc 1 (650*1) := by
    intro a ha
    simp only [exampleSet, mem_insert, mem_singleton] at ha
    rcases ha with h | h | h | h | h | h <;> subst a <;> exact mem_Icc.mpr ⟨by decide, by decide⟩
  have h := bound 1 exampleSet sub example_admissible
  have upper : (exampleSet.filter (fun x => 650*1 < 2*x)).card = 6 := by decide
  have top : (Ioc (649*1) (650*1) ∩ exampleSet).card = 0 := by decide
  rw [upper, top] at h
  omega

end Erdos13Exact649

#print axioms Erdos13Exact649.error_at_649
