import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

namespace CliqueComponents

/-- Total degree-product mass on good ordered clique pairs. -/
theorem pair_mass {ι : Type*} [DecidableEq ι] (C : Finset ι) (P : Finset (ι × ι))
    (d : ι → ℕ) (hP : P ⊆ C ×ˢ C) :
    ∑ p ∈ P, d p.1 * d p.2 ≤ (∑ u ∈ C, d u) * (∑ v ∈ C, d v) := by
  calc
    _ ≤ ∑ p ∈ C ×ˢ C, d p.1 * d p.2 := Finset.sum_le_sum_of_subset hP
    _ = _ := by
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Some good pivot has crossing-degree product at most half the crossing count. -/
theorem cheap_pivot {ι : Type*} (P : Finset ι) (weight : ι → ℕ) (c : ℕ)
    (present : P.Nonempty) (many : 2*c ≤ P.card)
    (mass : ∑ p ∈ P, weight p ≤ c*c) :
    ∃ p ∈ P, 2 * weight p ≤ c := by
  by_contra! h
  have lower : P.card * (c+1) ≤ ∑ p ∈ P, 2 * weight p := by
    calc
      P.card * (c+1) = ∑ _ ∈ P, (c+1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hp => by have := h p hp; omega)
  rw [← Finset.mul_sum] at lower
  have pos : 0 < P.card := Finset.card_pos.mpr present
  by_cases hz : c = 0
  · subst c
    have zero : (∑ p ∈ P, weight p) = 0 := by omega
    rw [zero] at lower
    omega
  · have scale := Nat.mul_le_mul_right (c+1) many
    nlinarith

/-- Apply the averaging bound directly to the crossing degrees of clique vertices. -/
theorem pivot_degree_bound {ι : Type*} [DecidableEq ι] (C : Finset ι)
    (P : Finset (ι × ι)) (d : ι → ℕ) (hP : P ⊆ C ×ˢ C)
    (present : P.Nonempty) (many : 2 * (∑ u ∈ C, d u) ≤ P.card) :
    ∃ p ∈ P, 2 * (d p.1 * d p.2) ≤ ∑ u ∈ C, d u :=
  cheap_pivot P (fun p => d p.1 * d p.2) _ present many (pair_mass C P d hP)

/-- The Schur correction can only introduce new errors in a rectangle. -/
theorem changed_entry {ι K : Type*} [Field K] (M : ι → ι → K) (v w : ι → K)
    (x y : ι) (h : M x y - v x * w y ≠ M x y) : v x ≠ 0 ∧ w y ≠ 0 := by
  constructor
  · intro hv
    simp [hv] at h
  · intro hw
    simp [hw] at h

/-- Mapping this rectangle to unordered pairs can only decrease its cardinality. -/
theorem rectangle_card {ι β : Type*} [DecidableEq β] (R C : Finset ι)
    (pack : ι → ι → β) :
    ((R ×ˢ C).image (fun p => pack p.1 p.2)).card ≤ R.card * C.card := by
  simpa only [Finset.card_product] using
    (Finset.card_image_le (s := R ×ˢ C) (f := fun p => pack p.1 p.2))

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The old block A, a crossing column b and row c, and a unit pivot. -/
def unitBlock (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K) :
    V × K →ₗ[K] W × K :=
  let f := LinearMap.fst K V K
  let g := LinearMap.snd K V K
  (A.comp f + b.comp g).prod (c.comp f + g)

theorem unitBlock_zero (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K)
    (x : V) (t : K) :
    unitBlock A b c (x,t) = 0 ↔ (A - b.comp c) x = 0 ∧ t = -c x := by
  change (A x + b t, c x + t) = (0,0) ↔ A x - b (c x) = 0 ∧ t = -c x
  constructor
  · intro h
    have hp : c x + t = 0 := congrArg Prod.snd h
    have ht : t = -c x := by linear_combination hp
    have ha : A x + b t = 0 := congrArg Prod.fst h
    exact ⟨by simpa [ht, sub_eq_add_neg] using ha, ht⟩
  · rintro ⟨ha, rfl⟩
    simpa [sub_eq_add_neg] using ha

def schurKernelEquiv (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K) :
    LinearMap.ker (A - b.comp c) ≃ₗ[K] LinearMap.ker (unitBlock A b c) where
  toFun x := ⟨(x.val, -c x.val), (unitBlock_zero A b c _ _).mpr ⟨x.property, rfl⟩⟩
  invFun y := ⟨y.val.1, ((unitBlock_zero A b c _ _).mp y.property).1⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((unitBlock_zero A b c _ _).mp y.property).2.symm
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -c (x.val + y.val) = -c x.val + -c y.val
      simp
  map_smul' a x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -c (a • x.val) = a • -c x.val
      simp

theorem rank_unitBlock [FiniteDimensional K V] (A : V →ₗ[K] W) (b : K →ₗ[K] W)
    (c : V →ₗ[K] K) :
    Module.finrank K (LinearMap.range (unitBlock A b c)) =
      Module.finrank K (LinearMap.range (A - b.comp c)) + 1 := by
  have before := LinearMap.finrank_range_add_finrank_ker (A - b.comp c)
  have after := LinearMap.finrank_range_add_finrank_ker (unitBlock A b c)
  have hk := (schurKernelEquiv A b c).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at after
  omega

/-- Closing arithmetic for both the recurrence and all its equality cases.
The two alternatives are the outside optimum at k−1 and k respectively. -/
theorem edit_dichotomy (keep drop e i c b : ℕ) (hi : i ≤ b) (restricted : drop ≤ e)
    (pivot : i+c ≤ b → i < b → keep ≤ e+c/2) :
    min keep (b+drop) ≤ e+i+c ∧
    (e+i+c ≤ min keep (b+drop) → c=0 ∧ (i=0 ∨ i=b)) := by
  have hl := min_le_left keep (b+drop)
  have hr := min_le_right keep (b+drop)
  by_cases h : i+c ≤ b
  · by_cases h' : i < b
    · have := pivot h h'
      omega
    · omega
  · omega

end CliqueComponents

#print axioms CliqueComponents.pair_mass
#print axioms CliqueComponents.cheap_pivot
#print axioms CliqueComponents.pivot_degree_bound
#print axioms CliqueComponents.changed_entry
#print axioms CliqueComponents.rectangle_card
#print axioms CliqueComponents.unitBlock_zero
#print axioms CliqueComponents.schurKernelEquiv
#print axioms CliqueComponents.rank_unitBlock
#print axioms CliqueComponents.edit_dichotomy
