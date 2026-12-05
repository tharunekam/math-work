module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Cast.Order

public section

namespace W66.RowSpan

open Finset Submodule Module

/-- If the selected row vectors span the original rows, then they have
the same common zero tests, simultaneously for every linear functional. -/
theorem common_zeros_of_span_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {s t : Set V} (h : span ℚ s = span ℚ t) (e : V →ₗ[ℚ] ℚ) :
    (∀ v ∈ s, e v = 0) ↔ (∀ v ∈ t, e v = 0) := by
  change s ⊆ LinearMap.ker e ↔ t ⊆ LinearMap.ker e
  calc
    s ⊆ LinearMap.ker e ↔ span ℚ s ≤ LinearMap.ker e := Submodule.span_le.symm
    _ ↔ span ℚ t ≤ LinearMap.ker e := by rw [h]
    _ ↔ t ⊆ LinearMap.ker e := Submodule.span_le

/-- Keep a subset of the original sites, uniformly for all linear tests. -/
theorem exists_spanning_sites {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (S : Finset ℕ) (v : ℕ → V) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card ≤ finrank ℚ V ∧
      ∀ e : V →ₗ[ℚ] ℚ, (∀ b ∈ S, e (v b) = 0) ↔ (∀ b ∈ T, e (v b) = 0) := by
  classical
  let s : Set V := v '' (S : Set ℕ)
  obtain ⟨t, hsub, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ s
  let rep (w : t) : ℕ := Classical.choose (hsub w.property)
  have hrep (w : t) : rep w ∈ S ∧ v (rep w) = w.val := Classical.choose_spec (hsub w.property)
  let T := Finset.univ.image rep
  have hTS : T ⊆ S := by
    intro b hb
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hrep w).1
  have hTC : T.card ≤ finrank ℚ V := by
    calc
      T.card ≤ (Finset.univ : Finset t).card := Finset.card_image_le
      _ = t.card := by simp
      _ = finrank ℚ (span ℚ s) := hcard
      _ ≤ finrank ℚ V := (span ℚ s).finrank_le
  refine ⟨T, hTS, hTC, fun e => ⟨fun hs b hb => hs b (hTS hb), ?_⟩⟩
  intro hT b hb
  have ht : ∀ w ∈ (t : Set V), e w = 0 := by
    intro w hw
    let u : t := ⟨w, hw⟩
    have hu : rep u ∈ T := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    simpa only [(hrep u).2] using hT (rep u) hu
  exact ((common_zeros_of_span_eq hspan e).1 ht) (v b) ⟨b, hb, rfl⟩

/-- The coefficient of the monomial indexed by J. -/
def coeff {k : ℕ} (p : Fin k → ℕ) (b : ℕ) (J : Finset (Fin k)) : ℚ :=
  ∏ i ∈ Jᶜ, -((b % p i : ℕ) : ℚ)

/-- Evaluate a squarefree coefficient row at an arbitrary residue vector. -/
noncomputable def eval {k : ℕ} (r : Fin k → ℕ) : (Finset (Fin k) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ J : Finset (Fin k), (∏ i ∈ J, (r i : ℚ)) • LinearMap.proj J

theorem eval_coeff {k : ℕ} (r p : Fin k → ℕ) (b : ℕ) :
    eval r (coeff p b) = ∏ i, ((r i : ℚ) - ((b % p i : ℕ) : ℚ)) := by
  rw [show (∏ i, ((r i : ℚ) - ((b % p i : ℕ) : ℚ))) =
      ∑ J : Finset (Fin k), (∏ i ∈ J, (r i : ℚ)) * ∏ i ∈ Jᶜ, -((b % p i : ℕ) : ℚ) by
    simpa only [sub_eq_add_neg] using
      Fintype.prod_add (fun i => (r i : ℚ)) (fun i => -((b % p i : ℕ) : ℚ))]
  simp [eval, coeff, LinearMap.sum_apply]

theorem eval_zero_iff {k : ℕ} (r p : Fin k → ℕ) (b : ℕ) :
    eval r (coeff p b) = 0 ↔ ∃ i, r i = b % p i := by
  rw [eval_coeff]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Sharp worst-case site bound. Every residue assignment covers the original
site set precisely when it covers the selected set of at most 2^k sites. -/
theorem exists_cover_witness {k : ℕ} (S : Finset ℕ) (p : Fin k → ℕ) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card ≤ 2 ^ k ∧ ∀ r : Fin k → ℕ,
      (∀ b ∈ S, ∃ i, r i = b % p i) ↔ (∀ b ∈ T, ∃ i, r i = b % p i) := by
  obtain ⟨T, hsub, hcard, hiff⟩ := exists_spanning_sites S (coeff p)
  refine ⟨T, hsub, ?_, fun r => ?_⟩
  · simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin] using hcard
  · simpa only [eval_zero_iff] using hiff (eval r)

end W66.RowSpan

#print axioms W66.RowSpan.common_zeros_of_span_eq
#print axioms W66.RowSpan.exists_cover_witness
