import W34Affine
import W34SignedSupport

namespace W34Maximum

open W34B3

/-- Exactly the admissible family in Erdos241.f, with its predicate named. -/
noncomputable def candidates (N r : ℕ) : Finset (Finset ℕ) :=
  open scoped Classical in
  (Finset.Icc 1 N).powerset.filter (fun A => IsBh A r)

/-- The finite maximum in Erdos241.f; unfolding IsBh and candidates gives
the upstream definition without changing any multiset or support condition. -/
noncomputable def maxCard (N r : ℕ) : ℕ :=
  (candidates N r).sup Finset.card

theorem isBh_empty (r : ℕ) : IsBh (∅ : Finset ℕ) r := by
  intro m₁ m₂ _ _ hm₁ hm₂ _
  have hempty : ∀ m : Multiset ℕ, (∀ x ∈ m, x ∈ (∅ : Finset ℕ)) → m = 0 := by
    intro m hm
    apply Multiset.card_eq_zero.mp
    by_contra hn
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hn)
    simpa using hm x hx
  exact (hempty m₁ hm₁).trans (hempty m₂ hm₂).symm

theorem mem_candidates {N r : ℕ} {A : Finset ℕ} :
    A ∈ candidates N r ↔ A ⊆ Finset.Icc 1 N ∧ IsBh A r := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_powerset]

theorem candidates_nonempty (N r : ℕ) : (candidates N r).Nonempty := by
  exact ⟨∅, mem_candidates.mpr ⟨Finset.empty_subset _, isBh_empty r⟩⟩

theorem exists_maximizer (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsBh A r ∧ A.card = maxCard N r := by
  obtain ⟨A, hA, hcard⟩ :=
    Finset.exists_mem_eq_sup (candidates N r) (candidates_nonempty N r) Finset.card
  obtain ⟨hsub, hBh⟩ := mem_candidates.mp hA
  exact ⟨A, hsub, hBh, hcard.symm⟩

theorem card_le_maxCard {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hBh : IsBh A r) :
    A.card ≤ maxCard N r := by
  exact Finset.le_sup (mem_candidates.mpr ⟨hA, hBh⟩)

theorem maxCard_le (N r : ℕ) : maxCard N r ≤ N := by
  obtain ⟨A, hA, _, hcard⟩ := exists_maximizer N r
  have h := Finset.card_le_card hA
  rw [Nat.card_Icc] at h
  omega

theorem maxCard_mono_left {N M r : ℕ} (hNM : N ≤ M) :
    maxCard N r ≤ maxCard M r := by
  obtain ⟨A, hA, hBh, hcard⟩ := exists_maximizer N r
  rw [← hcard]
  apply card_le_maxCard _ hBh
  intro a ha
  obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨ha₁, haN.trans hNM⟩

theorem maxCard_succ_le (N r : ℕ) :
    maxCard N (r + 1) ≤ maxCard N r := by
  obtain ⟨A, hA, hBh, hcard⟩ := exists_maximizer N (r + 1)
  rw [← hcard]
  exact card_le_maxCard hA (isBh_succ_down hBh)

/-- The checked finite bound on the actual maximum expression.
It has leading cubic coefficient 6 and does not prove the root asymptotic. -/
theorem elementary_maxCard_bound (N : ℕ) :
    maxCard N 3 ^ 2 * (maxCard N 3 - 1) / 2 + maxCard N 3 ≤ 3 * N - 2 := by
  obtain ⟨A, hA, hBh, hcard⟩ := exists_maximizer N 3
  rw [← hcard]
  exact W34SignedSupport.elementary_card_bound hBh hA

/-- This expression is the literal body of the upstream definition at r=3. -/
theorem elementary_upstream_expression_bound (N : ℕ) :
    let fN : ℕ := by
      classical
      exact ((Finset.Icc 1 N).powerset.filter (fun A =>
        ∀ m₁ m₂ : Multiset ℕ,
          m₁.card = 3 → m₂.card = 3 →
          (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
          m₁.sum = m₂.sum → m₁ = m₂)).sup Finset.card
    fN ^ 2 * (fN - 1) / 2 + fN ≤ 3 * N - 2 := by
  exact elementary_maxCard_bound N

end W34Maximum
