import Init

namespace MO515077.GeodesicDeletion

inductive Spelling (A : Type) where
  | empty : Spelling A
  | snoc : Spelling A → A → Spelling A

namespace Spelling

variable {A V : Type}

def length : Spelling A → Nat
  | .empty => 0
  | .snoc u _ => length u + 1

def endpoint (base : V) (step : V → A → V) : Spelling A → V
  | .empty => base
  | .snoc u j => step (endpoint base step u) j

inductive Erase : Spelling A → Spelling A → Prop where
  | last (u : Spelling A) (j : A) : Erase (.snoc u j) u
  | keep {u v : Spelling A} (j : A) : Erase u v → Erase (.snoc u j) (.snoc v j)

end Spelling

open Spelling

variable {A V : Type} (base : V) (step : V → A → V) (height : V → Nat)

def Geodesic (w : Spelling A) : Prop := height (endpoint base step w) = length w

def Cover (x y : V) : Prop :=
  ∃ w v, Erase w v ∧ endpoint base step w = x ∧ endpoint base step v = y ∧
    Geodesic base step height w ∧ Geodesic base step height v

variable (base_zero : height base = 0) (step_le : ∀ u j, height (step u j) ≤ height u + 1)

include base_zero step_le

theorem endpoint_bound (w : Spelling A) : height (endpoint base step w) ≤ length w := by
  induction w with
  | empty => exact Nat.le_of_eq base_zero
  | snoc u j ih =>
    exact Nat.le_trans (step_le _ _) (Nat.add_le_add_right ih 1)

theorem prefix_geodesic {w : Spelling A} {j : A}
    (h : Geodesic base step height (.snoc w j)) : Geodesic base step height w := by
  have lo := endpoint_bound base step height base_zero step_le w
  have hi := step_le (endpoint base step w) j
  change height (step (endpoint base step w) j) = length w + 1 at h
  unfold Geodesic
  omega

/-- The union over all possible terminal letters computes all single-letter deletions. -/
theorem cover_iff (realize : ∀ u, ∃ w : Spelling A,
    endpoint base step w = u ∧ Geodesic base step height w) (x y : V) :
    Cover base step height x y ↔ ∃ u j, step u j = x ∧ height x = height u + 1 ∧
      (y = u ∨ ∃ z, Cover base step height u z ∧ step z j = y ∧ height y = height z + 1) := by
  constructor
  · rintro ⟨w,v,d,rfl,rfl,hw,hv⟩
    cases d with
    | last u j =>
      refine ⟨_, j, rfl, ?_, Or.inl rfl⟩
      exact hw.trans (congrArg (· + 1) hv.symm)
    | @keep u v j e =>
      have hu := prefix_geodesic base step height base_zero step_le hw
      have hz := prefix_geodesic base step height base_zero step_le hv
      refine ⟨endpoint base step u, j, rfl, ?_, Or.inr ⟨endpoint base step v, ?_, rfl, ?_⟩⟩
      · exact hw.trans (congrArg (· + 1) hu.symm)
      · exact ⟨u,v,e,rfl,rfl,hu,hz⟩
      · exact hv.trans (congrArg (· + 1) hz.symm)
  · rintro ⟨u,j,rfl,hrad,hy⟩
    rcases hy with hy | ⟨z,hc,rfl,hz⟩
    · subst y
      obtain ⟨w,hw,hg⟩ := realize u
      refine ⟨.snoc w j,w,.last w j,congrArg (fun t => step t j) hw,hw,?_,hg⟩
      change height (step (endpoint base step w) j) = length w + 1
      rw [hw,hrad]
      exact congrArg (· + 1) (hw ▸ hg : height u = length w)
    · obtain ⟨w,v,e,hw,hv,hgw,hgv⟩ := hc
      refine ⟨.snoc w j,.snoc v j,.keep j e,congrArg (fun t => step t j) hw,
        congrArg (fun t => step t j) hv,?_,?_⟩
      · change height (step (endpoint base step w) j) = length w + 1
        rw [hw,hrad]
        exact congrArg (· + 1) (hw ▸ hgw : height u = length w)
      · change height (step (endpoint base step v) j) = length v + 1
        rw [hv,hz]
        exact congrArg (· + 1) (hv ▸ hgv : height z = length v)

#print axioms endpoint_bound
#print axioms prefix_geodesic
#print axioms cover_iff

end MO515077.GeodesicDeletion
