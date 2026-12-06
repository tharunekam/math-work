import OMAReductions.R_wp_hodge_conjecture_R1
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Simultaneous hyperplane avoidance on certified projective supports -/

namespace W863Avoidance

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

abbrev Coeffs (n k : ℕ) := Fin (k+1) × Fin (n+1)

/-- The hyperplane-tuple condition used verbatim in the registered definition. -/
def Avoids {n k : ℕ} (Y : Set (HSpace n)) (u : Coeffs n k → ℂ) : Prop :=
  ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
    ∃ j : Fin (k+1), (∑ i, u (j,i) * z i) ≠ 0

/-- A nonempty principal open set of tuples whose common hyperplane section misses Y. -/
def Certified {n : ℕ} (k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ∃ p : MvPolynomial (Coeffs n k) ℂ, p ≠ 0 ∧
    ∀ u : Coeffs n k → ℂ, MvPolynomial.eval u p ≠ 0 → Avoids Y u

/-- A finite product of nonzero complex polynomials has a common nonvanishing
evaluation, with every coefficient drawn from its own prescribed infinite set. -/
theorem common_nonzero_on_box {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, p i ≠ 0) (A : σ → Set ℂ) (infinite : ∀ j, (A j).Infinite) :
    ∃ u : σ → ℂ, (∀ j, u j ∈ A j) ∧ ∀ i ∈ s, MvPolynomial.eval u (p i) ≠ 0 := by
  classical
  let product := ∏ i ∈ s, p i
  have nonzero : product ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  by_contra! absent
  apply nonzero
  apply MvPolynomial.funext_set A infinite
  intro u hu
  obtain ⟨i, his, hi⟩ := absent u (fun j => hu j (Set.mem_univ j))
  change MvPolynomial.eval u (∏ i ∈ s, p i) = MvPolynomial.eval u 0
  rw [map_zero, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero his hi

/-- Even natural-number coefficients suffice for every finite family of
nonzero polynomial certificates over the complex numbers. -/
theorem common_natural_tuple {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, p i ≠ 0) :
    ∃ u : σ → ℕ, ∀ i ∈ s, MvPolynomial.eval (fun j => (u j : ℂ)) (p i) ≠ 0 := by
  classical
  have inf : (Set.range (fun a : ℕ => (a : ℂ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨v, grid, nonzero⟩ :=
    common_nonzero_on_box s p h (fun _ => Set.range (fun a : ℕ => (a : ℂ))) (fun _ => inf)
  choose u hu using grid
  have same : (fun j => (u j : ℂ)) = v := funext hu
  exact ⟨u, by simpa only [same] using nonzero⟩

theorem common_avoiding_tuple {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (cert : ∀ i ∈ s, Certified k (Y i)) :
    ∃ u : Coeffs n k → ℕ, ∀ i ∈ s, Avoids (Y i) (fun j => (u j : ℂ)) := by
  classical
  let I := {i // i ∈ s}
  have localCert : ∀ i : I, Certified k (Y i.val) := fun i => cert i.val i.property
  choose p hp good using localCert
  obtain ⟨u, hu⟩ := common_natural_tuple (Finset.univ : Finset I) p (fun i _ => hp i)
  exact ⟨u, fun i hi => good ⟨i,hi⟩ _ (hu ⟨i,hi⟩ (Finset.mem_univ _))⟩

/-- Finite unions of certified supports obey the same dimension bound, using
one tuple for all components. Algebraicity of a union comes from canonical R1. -/
theorem smallSupport_finset_union {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (alg : ∀ i ∈ s, ProjAlg n (Y i))
    (cert : ∀ i ∈ s, Certified k (Y i)) :
    SmallSupport n k (⋃ i ∈ s, Y i) := by
  classical
  have algebraic : ∀ t : Finset ι, (∀ i ∈ t, ProjAlg n (Y i)) →
      ProjAlg n (⋃ i ∈ t, Y i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa using OMA.R_wp_hodge_conjecture_R1.projAlg_empty n
    | @insert i t hi ih =>
      intro ht
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact OMA.R_wp_hodge_conjecture_R1.projAlg_union (ht i (Finset.mem_insert_self _ _))
        (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
  obtain ⟨u, hu⟩ := common_avoiding_tuple s Y cert
  refine ⟨algebraic s alg, fun j i => (u (j,i) : ℂ), ?_⟩
  intro z hz hy
  obtain ⟨i, hi, hY⟩ : ∃ i ∈ s, projPt z ∈ Y i := by simpa using hy
  exact hu i hi z hz hY

end W863Avoidance
