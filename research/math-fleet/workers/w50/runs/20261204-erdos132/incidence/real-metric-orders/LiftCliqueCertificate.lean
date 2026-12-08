import Mathlib

namespace Erdos132.LiftCliqueCertificate

variable {V : Type*} [DecidableEq V]

/-- Vertices in a lifted chart must satisfy every distance-code constraint. -/
def Compatible (edge : V → V → Bool) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → edge x y = true

/-- No compatible extension that passes the geometric test can reach the
given size. The test may inspect both old pinned and newly selected sites. -/
def Reject (edge : V → V → Bool) (valid : Finset V → Prop)
    (fixed candidates : Finset V) (need : ℕ) : Prop :=
  ∀ s ⊆ candidates, Compatible edge s → valid (fixed ∪ s) → s.card < need

theorem size_leaf (edge : V → V → Bool) (valid : Finset V → Prop)
    (fixed candidates : Finset V) (need : ℕ) (small : candidates.card < need) :
    Reject edge valid fixed candidates need := by
  intro s sub _ _
  exact (Finset.card_le_card sub).trans_lt small

/-- A proper coloring bounds every compatible subset, even with an
independent additional geometric predicate on the entire extension. -/
theorem color_leaf (edge : V → V → Bool) (valid : Finset V → Prop)
    (fixed candidates : Finset V) (need colors : ℕ) (few : colors < need)
    (c : V → Fin colors)
    (proper : ∀ x ∈ candidates, ∀ y ∈ candidates, x ≠ y →
      edge x y = true → c x ≠ c y) :
    Reject edge valid fixed candidates need := by
  intro s sub compatible _
  have inj : Function.Injective (fun x : ↥s => c x.1) := by
    intro a b eq
    apply Subtype.ext
    by_contra different
    exact (proper a.1 (sub a.2) b.1 (sub b.2) different
      (compatible a.1 a.2 b.1 b.2 different)) eq
  have bound := Fintype.card_le_of_injective (fun x : ↥s => c x.1) inj
  have size : s.card ≤ colors := by simpa using bound
  exact size.trans_lt few

/-- The two branches decide whether the pivot is used. Including it
restricts every other selected site to its graph neighborhood. -/
theorem split (edge : V → V → Bool) (valid : Finset V → Prop)
    (fixed candidates : Finset V) (v : V) (need : ℕ)
    (without : Reject edge valid fixed (candidates.erase v) (need+1))
    (withVertex : Reject edge valid (insert v fixed)
      ((candidates.erase v).filter fun x => edge v x = true) need) :
    Reject edge valid fixed candidates (need+1) := by
  intro s sub compatible physical
  by_cases present : v ∈ s
  · have rest : s.erase v ⊆ (candidates.erase v).filter (fun x => edge v x = true) := by
      intro x hx
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,sub mem⟩,
        compatible v present x mem ne.symm⟩
    have agrees : Compatible edge (s.erase v) := by
      intro x hx y hy xy
      exact compatible x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) xy
    have joined : insert v fixed ∪ s.erase v = fixed ∪ s := by
      ext x
      by_cases eq : x = v
      · subst x
        simp [present]
      · simp [eq]
    have bound := withVertex (s.erase v) rest agrees (by rwa [joined])
    rw [Finset.card_erase_of_mem present] at bound
    omega
  · apply without s _ compatible physical
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => present (eq ▸ hx), sub hx⟩

/-- A forbidden triangle already in the pinned set discards every
extension when validity passes to subsets. -/
theorem invalid_fixed (edge : V → V → Bool) (valid : Finset V → Prop)
    (hereditary : ∀ s t : Finset V, s ⊆ t → valid t → valid s)
    (fixed candidates : Finset V) (need : ℕ) (bad : ¬valid fixed) :
    Reject edge valid fixed candidates need := by
  intro s _ _ physical
  exact (bad (hereditary fixed (fixed ∪ s) Finset.subset_union_left physical)).elim

#print axioms size_leaf
#print axioms color_leaf
#print axioms split
#print axioms invalid_fixed
end Erdos132.LiftCliqueCertificate
