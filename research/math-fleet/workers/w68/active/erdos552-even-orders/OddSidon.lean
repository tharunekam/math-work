import W18Sidon
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Regularity of W18's loop-free sum graphs at odd orders. -/

namespace W68OddSidon

open Finset W18Sidon

variable {Γ : Type*} [AddCommGroup Γ]

/-- Multiplication by two on a finite abelian group of odd order is a bijection. -/
theorem double_bijective [Fintype Γ] (hodd : Odd (Fintype.card Γ)) :
    Function.Bijective (fun x : Γ => x + x) := by
  obtain ⟨m, hm⟩ := hodd
  have half (x : Γ) : (m + 1) • x + (m + 1) • x = x := by
    calc
      _ = ((m + 1) + (m + 1)) • x := by rw [← add_nsmul]
      _ = (Fintype.card Γ + 1) • x := by rw [show m + 1 + (m + 1) = Fintype.card Γ + 1 by omega]
      _ = x := by rw [add_nsmul, card_nsmul_eq_zero, one_nsmul, zero_add]
  constructor
  · intro x y h
    change x + x = y + y at h
    simpa only [smul_add, half] using congrArg (fun z : Γ => (m + 1) • z) h
  · intro x
    exact ⟨(m + 1) • x, half x⟩

variable [Fintype Γ] [DecidableEq Γ]

/-- Exactly one vertex loses its loop for each permitted sum. -/
theorem count_removed_loops (A : Finset Γ) (hodd : Odd (Fintype.card Γ)) :
    (univ.filter (fun x : Γ => x + x ∈ A)).card = A.card := by
  apply Finset.card_bijective (fun x : Γ => x + x) (double_bijective hodd)
  intro x
  simp

/-- For a nonempty set of permitted sums, the lower degree occurs exactly |A| times. -/
theorem count_lower_degree (A : Finset Γ) (hne : A.Nonempty) (hodd : Odd (Fintype.card Γ)) :
    (univ.filter (fun x : Γ => (sumGraph A).degree x = A.card - 1)).card = A.card := by
  have hpos := Finset.card_pos.mpr hne
  have hdiff : A.card ≠ A.card - 1 := by omega
  have hsets : univ.filter (fun x : Γ => (sumGraph A).degree x = A.card - 1) =
      univ.filter (fun x : Γ => x + x ∈ A) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, degree_sumGraph]
    by_cases hx : x + x ∈ A <;> simp [hx, hdiff]
  rw [hsets, count_removed_loops A hodd]

/-- At odd order the empty and full permitted sets are the only regular sum graphs. -/
theorem regular_iff (A : Finset Γ) (hodd : Odd (Fintype.card Γ)) :
    (∃ k : ℕ, ∀ x : Γ, (sumGraph A).degree x = k) ↔ A = ∅ ∨ A = univ := by
  constructor
  · rintro ⟨k, hk⟩
    rcases A.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
    · exact Or.inl hempty
    right
    apply Finset.ext
    intro b
    simp only [Finset.mem_univ, iff_true]
    by_contra hb
    obtain ⟨u, hu⟩ := (double_bijective hodd).2 a
    obtain ⟨v, hv⟩ := (double_bijective hodd).2 b
    have low := hk u
    have high := hk v
    change u + u = a at hu
    change v + v = b at hv
    rw [degree_sumGraph, hu, if_pos ha] at low
    rw [degree_sumGraph, hv, if_neg hb] at high
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨0, fun x => by simp [degree_sumGraph]⟩
    · exact ⟨(Finset.univ : Finset Γ).card - 1, fun x => by simp [degree_sumGraph]⟩

omit [Fintype Γ] [DecidableEq Γ] in
/-- A nontrivial group cannot be a strong Sidon set: zero has two decompositions. -/
theorem univ_not_sidon [Nontrivial Γ] : ¬ IsSidon (Set.univ : Set Γ) := by
  intro h
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ)
  rcases h 0 (Set.mem_univ _) t (Set.mem_univ _) 0 (Set.mem_univ _)
      (-t) (Set.mem_univ _) (by simp) with hp | hp
  · exact ht hp.1.symm
  · exact ht hp.2.symm

/-- No positive regular graph in W18's strong Sidon family occurs at odd order. -/
theorem no_positive_regular [Nontrivial Γ] (A : Finset Γ) (hs : IsSidon (A : Set Γ))
    (hodd : Odd (Fintype.card Γ)) {k : ℕ} (hk : 0 < k) :
    ¬ ∀ x : Γ, (sumGraph A).degree x = k := by
  intro h
  rcases (regular_iff A hodd).mp ⟨k, h⟩ with rfl | rfl
  · have hz := h 0
    simp [degree_sumGraph] at hz
    omega
  · exact univ_not_sidon (Γ := Γ) (by simpa using hs)

/-- Every interval in the registered reduction contains an odd order excluded from
the positive regular strong Sidon sum graphs. -/
theorem square_band (k c : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 ∧ Odd N ∧
      ∀ (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ],
        Fintype.card Γ = N → ∀ A : Finset Γ, IsSidon (A : Set Γ) →
          ¬ ∀ x : Γ, (sumGraph A).degree x = k := by
  let s := (k + c + 1) ^ 2
  let N := 2 * (s / 2) + 1
  have hlow : s ≤ N := by dsimp [N]; omega
  have hhigh : N ≤ s + 1 := by dsimp [N]; omega
  have hband : s + 1 < (k + c + 3) ^ 2 := by
    calc
      s + 1 < s + (4 * (k + c) + 8) := by omega
      _ = (k + c + 3) ^ 2 := by dsimp [s]; ring
  have hodd : Odd N := ⟨s / 2, rfl⟩
  refine ⟨N, hlow, lt_of_le_of_lt hhigh hband, hodd, ?_⟩
  intro Γ _ _ _ _ hcard A hs
  exact no_positive_regular A hs (hcard.symm ▸ hodd) hk

end W68OddSidon
