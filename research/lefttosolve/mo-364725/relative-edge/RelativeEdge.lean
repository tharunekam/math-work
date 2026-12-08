import Mathlib

namespace MO364725.Resume.RelativeEdge

variable {P A B C U V W : Type*}
variable [AddCommGroup P] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

/-- Relative exactness of the common-link modulo the edge-link is equivalent
to the filling property for cycles in the signed paired kernel. -/
theorem relative_iff_paired_filling
    (f : P →+ A) (d : A →+ B) (e : B →+ C)
    (g : U →+ V) (h : V →+ W)
    (j : U →+ A) (i : V →+ B) (k : W →+ C)
    (df : ∀ u, d (f u) = 0) (ed : ∀ x, e (d x) = 0)
    (comm : ∀ v, d (j v) = i (g v))
    (comm' : ∀ y, e (i y) = k (h y))
    (hi : Function.Injective i) (hk : Function.Injective k) :
    (∀ x : A, (∃ y : V, d x = i y) →
      ∃ u : P, ∃ v : U, -f u + j v = x) ↔
    (∀ x : A, ∀ y : V, (-d x + i y = 0 ∧ h y = 0) →
      ∃ u : P, ∃ v : U, -f u + j v = x ∧ g v = y) := by
  constructor
  · intro rel x y hy
    have hxy : i y = d x := by
      calc
        i y = d x + (-d x + i y) := by abel
        _ = d x := by rw [hy.1, add_zero]
    obtain ⟨u, v, hv⟩ := rel x ⟨y, hxy.symm⟩
    refine ⟨u, v, hv, hi ?_⟩
    calc
      i (g v) = d (j v) := (comm v).symm
      _ = d (-f u + j v) := by rw [map_add, map_neg, df, neg_zero, zero_add]
      _ = d x := congrArg d hv
      _ = i y := hxy.symm
  · intro paired x hx
    obtain ⟨y, hxy⟩ := hx
    have hz : h y = 0 := by
      apply hk
      rw [map_zero, ← comm', ← hxy, ed]
    obtain ⟨u, v, hv, _⟩ := paired x y ⟨by rw [hxy, neg_add_cancel], hz⟩
    exact ⟨u, v, hv⟩

end MO364725.Resume.RelativeEdge
