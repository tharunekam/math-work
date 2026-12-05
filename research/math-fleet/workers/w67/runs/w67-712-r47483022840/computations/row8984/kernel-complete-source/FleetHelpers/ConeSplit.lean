import FleetHelpers.ConeCertificates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic

noncomputable section
namespace FleetHelpers.ConeSplit
open scoped BigOperators
open Finset FleetHelpers.ConeCertificates
variable {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]

/-- Subdivide the cone by adding the two indicated generators and
replacing the first of them by their sum. -/
def replace (r : J → V) (p q : J) (i : J) : V :=
  if i = p then r p + r q else r i

private theorem side (r : J → V) (a : J → ℝ) (p q : J) (pq : p ≠ q)
    (nn : ∀ i, 0 ≤ a i) (small : a p ≤ a q) :
    generated (replace r p q) (∑ i, a i • r i) := by
  let b (i : J) := if i = q then a q - a p else a i
  refine ⟨b, ?_, ?_⟩
  · intro i
    by_cases h : i = q
    · simp [b,h,sub_nonneg.mpr small]
    · simpa [b,h] using nn i
  have term (i : J) : b i • replace r p q i = a i • r i +
      (if i = p then a p • r q else 0) - (if i = q then a p • r q else 0) := by
    by_cases hp : i = p
    · subst i
      simp [b,replace,pq,smul_add]
    by_cases hq : i = q
    · subst i
      simp [b,replace,pq.symm,sub_smul]
    · simp [b,replace,hp,hq]
  simp_rw [term]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem covers (r : J → V) (p q : J) (pq : p ≠ q) (x : V) (hx : generated r x) :
    generated (replace r p q) x ∨ generated (replace r q p) x := by
  obtain ⟨a,nn,rfl⟩ := hx
  rcases le_total (a p) (a q) with hp|hq
  · exact Or.inl (side r a p q pq nn hp)
  · exact Or.inr (side r a q p pq.symm nn hq)
end FleetHelpers.ConeSplit
