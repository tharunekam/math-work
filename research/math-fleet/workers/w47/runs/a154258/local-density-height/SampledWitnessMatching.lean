import Mathlib

namespace A154258.SampledWitnesses

/-- Ordered pairs of distinct sampled squared indices assigned to the same ordinary index. -/
def collisions {τ σ : Type*} [DecidableEq σ] (T : Finset τ) (ordinary : τ → σ) : ℕ :=
  ∑ s ∈ T.image ordinary,
    (T.filter fun t => ordinary t = s).card * ((T.filter fun t => ordinary t = s).card - 1)

private theorem sq_as_degree (d : ℕ) : d^2 = d + d*(d-1) := by
  cases d with
  | zero => decide
  | succ d =>
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

theorem occupied_rows {τ σ : Type*} [DecidableEq σ] (T : Finset τ) (ordinary : τ → σ) :
    T.card^2 ≤ (T.image ordinary).card * (T.card + collisions T ordinary) := by
  let degree := fun s => (T.filter fun t => ordinary t = s).card
  have mass : T.card = ∑ s ∈ T.image ordinary, degree s :=
    Finset.card_eq_sum_card_image ordinary T
  have energy : (∑ s ∈ T.image ordinary, (degree s)^2) = T.card + collisions T ordinary := by
    simp_rw [sq_as_degree]
    rw [Finset.sum_add_distrib, ← mass]
  have c := Finset.sum_mul_sq_le_sq_mul_sq (T.image ordinary) (fun _ => (1:ℕ)) degree
  simpa [← mass, energy] using c

theorem sampled_matching {τ σ : Type*} [DecidableEq σ] (T : Finset τ) (ordinary : τ → σ) :
    ∃ M : Finset τ, M ⊆ T ∧ Set.InjOn ordinary (M : Set τ) ∧
      T.card^2 ≤ M.card * (T.card + collisions T ordinary) := by
  classical
  let rows := T.image ordinary
  have witness (s : rows) : ∃ t ∈ T, ordinary t = s.val := Finset.mem_image.mp s.property
  let representative : rows → τ := fun s => Classical.choose (witness s)
  have spec (s : rows) : representative s ∈ T ∧ ordinary (representative s) = s.val :=
    Classical.choose_spec (witness s)
  have inj : Function.Injective representative := by
    intro a b hab
    apply Subtype.ext
    exact (spec a).2.symm.trans ((congrArg ordinary hab).trans (spec b).2)
  let M := rows.attach.image representative
  refine ⟨M, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact (spec s).1
  · intro t ht u hu h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    apply congrArg representative
    apply Subtype.ext
    exact (spec s).2.symm.trans (h.trans (spec v).2)
  · have size : M.card = rows.card := by
      change (rows.attach.image representative).card = rows.card
      rw [Finset.card_image_of_injective _ inj, Finset.card_attach]
    rw [size]
    exact occupied_rows T ordinary

/-- A finite incidence budget converts many occupied squared indices into a matching. -/
theorem matching_of_budget {τ σ : Type*} [DecidableEq σ] (T : Finset τ) (ordinary : τ → σ)
    (k b : ℕ) (occupied : k ≤ T.card) (budget : T.card + collisions T ordinary ≤ b) :
    ∃ M : Finset τ, M ⊆ T ∧ Set.InjOn ordinary (M : Set τ) ∧ k^2 ≤ M.card * b := by
  obtain ⟨M, hMT, hI, hsize⟩ := sampled_matching T ordinary
  refine ⟨M, hMT, hI, ?_⟩
  calc
    k^2 ≤ T.card^2 := Nat.pow_le_pow_left occupied 2
    _ ≤ M.card * (T.card + collisions T ordinary) := hsize
    _ ≤ M.card * b := Nat.mul_le_mul_left _ budget

/-- Normalized second moments of two finite lists bound their mixed sum. -/
theorem cross_sum_bound {ι : Type*} (S : Finset ι) (a b : ι → ℚ) (A B : ℚ)
    (ha : (∑ i ∈ S, (a i)^2) ≤ A) (hb : (∑ i ∈ S, (b i)^2) ≤ B) :
    (∑ i ∈ S, a i * b i)^2 ≤ A*B := by
  have h0 : 0 ≤ ∑ i ∈ S, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ ∑ i ∈ S, (b i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (Finset.sum_mul_sq_le_sq_mul_sq S a b).trans (mul_le_mul ha hb h1 (h0.trans ha))

end A154258.SampledWitnesses
