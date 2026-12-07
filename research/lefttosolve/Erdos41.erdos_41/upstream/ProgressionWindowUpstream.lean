module

public import CountingWindowFiniteUpstream

/-! Transport finite physical counting windows to arithmetic progressions. -/

@[expose] public section
namespace Erdos41.ProgressionWindow
open Set

private theorem affine_sum (t q : ℕ) (u : Multiset ℕ) :
    (u.map (fun x => t + q*x)).sum = t*u.card + q*u.sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih,
      Nat.mul_add, Nat.mul_one]
    omega

/-- A positive-step affine pullback of a set with unique h-term
multiset sums has unique h-term multiset sums, for every h. -/
theorem affine_preimage (A : Set ℕ) (h t q : ℕ) (positive : 0 < q)
    (B : NtupleCondition A h) :
    NtupleCondition ((fun x => t + q*x) ⁻¹' A) h := by
  let f (x : ℕ) := t + q*x
  have injective : Function.Injective f := by
    intro i j eq
    have equal : q*i = q*j := Nat.add_left_cancel eq
    exact Nat.eq_of_mul_eq_mul_left positive equal
  intro u v hu hv cu cv same
  apply Multiset.map_injective injective
  have supported (w : Multiset ℕ) (hw : ∀x∈w, f x ∈ A) :
      ∀y∈w.map f, y ∈ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hw x hx
  apply B (u.map f) (v.map f) (supported u hu) (supported v hv)
  · simpa using cu
  · simpa using cv
  · change (u.map (fun x => t + q*x)).sum = (v.map (fun x => t + q*x)).sum
    rw [affine_sum, affine_sum, cu, cv, same]

/-- Exactly the same count is obtained by pulling the sites back to
the rank axis or by intersecting with the physical progression. -/
theorem progression_count (A : Set ℕ) (t q N : ℕ) (positive : 0 < q) :
    (A ∩ ((fun x => t + q*x) '' Set.Icc 1 N)).ncard =
      (((fun x => t + q*x) ⁻¹' A) ∩ Set.Icc 1 N).ncard := by
  let f (x : ℕ) := t + q*x
  have injective : Function.Injective f := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq)
  have image : f '' (f ⁻¹' A ∩ Set.Icc 1 N) = A ∩ f '' Set.Icc 1 N := by
    ext y
    constructor
    · rintro ⟨x, ⟨ha, hx⟩, rfl⟩
      exact ⟨ha, x, hx, rfl⟩
    · rintro ⟨ha, x, hx, rfl⟩
      exact ⟨x, ⟨ha, hx⟩, rfl⟩
  change (A ∩ f '' Set.Icc 1 N).ncard = (f ⁻¹' A ∩ Set.Icc 1 N).ncard
  rw [← image, Set.ncard_image_of_injective _ injective]

/-- Every one-based finite-window violation controls all arithmetic
progression counts uniformly in the origin and positive step. -/
theorem counting_of_window (lo top : ℕ) (nonempty : lo < top) (bound : ℕ → ℕ)
    (violation : ∀ a : ℕ → ℕ,
      (∀ i j, lo < i → i ≤ top → lo < j → j ≤ top → a i = a j → i = j) →
      ListTripleBridge.Unique (fun x => ∃ i, lo < i ∧ i ≤ top ∧ a i = x) →
      ∃ i, lo < i ∧ i ≤ top ∧ bound i < a i)
    (A : Set ℕ) (B : NtupleCondition A 3) (t q : ℕ) (positive : 0 < q) :
    ∃ m : ℕ, lo < m ∧ m ≤ top ∧
      (A ∩ ((fun x => t + q*x) '' Set.Icc 1 (bound m))).ncard < m := by
  obtain ⟨m, low, high, short⟩ := PrefixSearch.counting_of_window_all lo top nonempty bound
    violation ((fun x => t + q*x) ⁻¹' A) (affine_preimage A 3 t q positive B)
  exact ⟨m, low, high, (progression_count A t q (bound m) positive).trans_lt short⟩

/-- Concrete finite shortfall inside every positive-step progression. -/
theorem shifted_cube_45 (A : Set ℕ) (B : NtupleCondition A 3)
    (t q : ℕ) (positive : 0 < q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^45 ∧
      (A ∩ ((fun x => t + q*x) '' Set.Icc 1 ((m+17769884893)^3))).ncard < m :=
  counting_of_window 0 (2^45) (by decide) (fun m => (m+17769884893)^3)
    AdditiveUnit45Window.shifted A B t q positive

end Erdos41.ProgressionWindow
#print axioms Erdos41.ProgressionWindow.affine_preimage
#print axioms Erdos41.ProgressionWindow.progression_count
#print axioms Erdos41.ProgressionWindow.counting_of_window
#print axioms Erdos41.ProgressionWindow.shifted_cube_45
