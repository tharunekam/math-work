import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RingChordSpectrum

open Finset
open scoped Classical

@[instance_reducible] private noncomputable def rootFintype (m : ℕ) [NeZero m] : Fintype (rootsOfUnity m ℂ) :=
  Fintype.ofFinite _

attribute [local instance] rootFintype

/-- The nonidentity angular offsets of a complete regular polygon. -/
noncomputable def offsets (m : ℕ) [NeZero m] : Finset (rootsOfUnity m ℂ) :=
  Finset.univ.erase 1

private theorem self_inverse {u : ℂˣ} (h : u⁻¹ = u) : u = 1 ∨ u = -1 := by
  have hu : u*u = 1 := by calc
    u*u = u⁻¹*u := congrArg (fun x => x*u) h.symm
    _ = 1 := inv_mul_cancel u
  have hsq := congrArg (fun a : ℂˣ => (a : ℂ)) hu
  change (u : ℂ)*(u : ℂ) = 1 at hsq
  have fac : ((u : ℂ)-1)*((u : ℂ)+1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp fac with e|e
  · exact Or.inl (Units.ext (sub_eq_zero.mp e))
  · right
    apply Units.ext
    change (u : ℂ) = -1
    linear_combination e

/-- Pairing roots with their inverses counts every nonidentity phase twice,
except possibly the single real phase -1. This gives the usual floor(m/2)
bound on an arbitrary inversion-invariant observable. -/
theorem twice_card {Y : Type*} [DecidableEq Y] {m : ℕ} [NeZero m] (f : ℂˣ → Y)
    (symmetry : ∀ p ∈ offsets m, f ((p : ℂˣ)⁻¹) = f (p : ℂˣ)) :
    2 * ((offsets m).image (fun p : rootsOfUnity m ℂ => f (p : ℂˣ))).card ≤ m := by
  classical
  let S := offsets m
  let val : rootsOfUnity m ℂ → Y := fun p => f (p : ℂˣ)
  let D := S.image val
  let exceptional := f (-1)
  have fiber : ∀ d ∈ D, 2 ≤ (S.filter (fun p => val p = d)).card +
      (if d = exceptional then 1 else 0) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    let F := S.filter (fun x => val x = val p)
    have pF : p ∈ F := mem_filter.mpr ⟨hp,rfl⟩
    by_cases he : val p = exceptional
    · have positive := Finset.card_pos.mpr (⟨p,pF⟩ : F.Nonempty)
      change 2 ≤ F.card + (if val p = exceptional then 1 else 0)
      simp only [if_pos he]
      omega
    · have pn : p ≠ 1 := (mem_erase.mp hp).1
      have invn : p⁻¹ ≠ 1 := by simpa using pn
      have piS : p⁻¹ ∈ S := mem_erase.mpr ⟨invn,mem_univ _⟩
      have piF : p⁻¹ ∈ F := mem_filter.mpr ⟨piS,symmetry p hp⟩
      have different : p⁻¹ ≠ p := by
        intro eq
        have eq' : (p : ℂˣ)⁻¹ = (p : ℂˣ) := congrArg Subtype.val eq
        rcases self_inverse eq' with one|neg
        · exact pn (Subtype.ext one)
        · exact he (congrArg f neg)
      have sub : ({p⁻¹,p} : Finset _) ⊆ F := by
        intro x hx
        rcases mem_insert.mp hx with rfl|ex
        · exact piF
        · obtain rfl := mem_singleton.mp ex
          exact pF
      have count := Finset.card_le_card sub
      change 2 ≤ F.card + (if val p = exceptional then 1 else 0)
      simpa [he,different] using count
  have partition : S.card = ∑ d ∈ D, (S.filter (fun p => val p = d)).card :=
    Finset.card_eq_sum_card_image val S
  have extra : (∑ d ∈ D, (if d = exceptional then 1 else 0 : ℕ)) ≤ 1 := by
    by_cases h : exceptional ∈ D <;> simp [h]
  have mass : D.card*2 ≤ S.card + (∑ d ∈ D, (if d = exceptional then 1 else 0 : ℕ)) := by
    calc
      _ = ∑ _d ∈ D, (2 : ℕ) := by simp
      _ ≤ ∑ d ∈ D, ((S.filter (fun p => val p=d)).card+(if d=exceptional then 1 else 0)) :=
        Finset.sum_le_sum fiber
      _ = _ := by rw [Finset.sum_add_distrib,← partition]
  have mcard : Fintype.card (rootsOfUnity m ℂ) = m := by
    simpa only [← Nat.card_eq_fintype_card] using Complex.card_rootsOfUnity m
  have ssize : S.card = m - 1 := by
    simp [S,offsets,mcard]
  have positive : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  change 2 * D.card ≤ m
  omega

end Erdos132.RingChordSpectrum
#print axioms Erdos132.RingChordSpectrum.twice_card
