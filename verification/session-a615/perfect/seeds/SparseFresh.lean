import SparseTable
import ClassifierStripRename

/-! # One branch suffices for all unused opposite labels
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

theorem empty_row (s : Bool) (x : V) : ({} : Table).row s x = 0 := by
  cases s <;> simp [Table.row,Table.get,rowMask]

theorem empty_ok (P : Bool → V → V → Prop) : Admissible {} P := by
  intro s x y e
  simp [empty_row] at e

theorem base_ok {R : Inc} (h : ValidInc 35 R) (b : Binary R) : Ok R {} := by
  refine ⟨h,b,empty_ok _,empty_ok _,empty_ok _,empty_ok _,?_⟩
  change SymmI {}
  intro s x y
  simp [empty_row]

theorem addFresh {R : Inc} {q : Data} (h : Ok R q) (s : Bool) (x y f : V)
    (fy : f ≤ y) (e : side R s x y = true)
    (emptyB : q.ban = {}) (emptyC : q.cut = {})
    (unusedG : ∀ u v : V, v ∈ bits (q.g.row (!s) u) → u < f)
    (unusedD : ∀ u v : V, v ∈ bits (q.req.row (!s) u) → u < f ∧ v < f) :
    ∃ R', Ok R' {q with g := q.g.addI s x f} := by
  let p : Perms := fun t => if t = s then Equiv.refl V else Equiv.swap f y
  have fixed (u : V) : p s u = u := by simp [p]
  have swap (u : V) (lt : u < f) : p (!s) u = u := by
    have ne : (!s) ≠ s := by cases s <;> decide
    simp only [p,if_neg ne]
    exact Equiv.swap_apply_of_ne_of_ne lt.ne (lt.trans_le fy).ne
  have dirs (t : Bool) : t = s ∨ t = !s := by
    cases t <;> cases s <;> decide
  have old : Ok (renamed R p) q := by
    refine ⟨h.valid.perm _ _,renamed_binary p h.binary,?_,?_,?_,?_,h.symm⟩
    · intro t u v hit
      have inc : side R t u v = true := h.edges _ _ _ hit
      rw [renamed_side]
      change side R t (p t u) (p (!t) v) = true
      rcases dirs t with st|et
      · subst t
        rw [fixed,swap v (unusedG v u ((h.symm _ _ _).mp hit))]
        exact inc
      · subst t
        rw [Bool.not_not,swap u (unusedG u v hit),fixed]
        exact inc
    · rw [emptyB]
      exact empty_ok _
    · intro t u v hit
      have far := h.far _ _ _ hit
      apply (renamed_distant R p t u v).mpr
      rcases dirs t with st|et
      · subst t
        rw [fixed,fixed]
        exact far
      · subst t
        obtain ⟨a,b⟩ := unusedD u v hit
        rw [swap _ a,swap _ b]
        exact far
    · rw [emptyC]
      exact empty_ok _
  refine ⟨renamed R p,old.addI ?_⟩
  have ne : (!s) ≠ s := by cases s <;> decide
  rw [renamed_side]
  change side R s (p s x) (p (!s) f) = true
  have fresh : p (!s) f = y := by simp [p,ne]
  rw [fixed,fresh]
  exact e

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.base_ok
#print axioms Cage70.Strip.Search.addFresh
