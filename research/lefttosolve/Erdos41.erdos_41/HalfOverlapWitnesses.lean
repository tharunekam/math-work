module
prelude
public import ListTripleBridge
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.HalfOverlapWitnesses
open ListTripleBridge

private theorem supported {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x∈[a,b,c], P x := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> assumption

/-- A B₃ set containing the target can keep at most one endpoint of a
two-site obstruction pair. -/
theorem incompatible {P : Nat → Prop} (B : Unique P) {n u : Nat} (hu : 0<u) (hn : P n) :
    ¬(P (n+2*u) ∧ P (n+3*u)) := by
  rintro ⟨h₂,h₃⟩
  have perm := B [n+2*u,n+2*u,n+2*u] [n+3*u,n+3*u,n]
    (supported h₂ h₂ h₂) (supported h₃ h₃ hn) rfl rfl (by
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega)
  have hm := perm.mem_iff.mp (show n+2*u ∈ [n+2*u,n+2*u,n+2*u] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

def batch (n : Nat) : List Nat → List Nat
  | [] => []
  | u::us => (n+2*u)::(n+3*u)::batch n us

theorem half (keep : Nat → Bool) (B : Unique (fun x => keep x=true))
    {n : Nat} (hn : keep n=true) (steps : List Nat) (positive : ∀ u∈steps, 0<u) :
    ((batch n steps).filter keep).length ≤ steps.length := by
  induction steps with
  | nil => simp [batch]
  | cons u us ih =>
    have tail := ih (fun a ha => positive a (List.mem_cons_of_mem _ ha))
    have excluded := incompatible B (positive u List.mem_cons_self) hn
    cases a : keep (n+2*u) <;> cases b : keep (n+3*u)
    all_goals first
      | exact False.elim (excluded ⟨a,b⟩)
      | (simp [batch,a,b] <;> omega)

theorem prefix_budget (keep : Nat → Bool) (B : Unique (fun x => keep x=true))
    {n : Nat} (hn : keep n=true) (old steps : List Nat) (positive : ∀ u∈steps, 0<u) :
    ((old++batch n steps).filter keep).length ≤ old.length+steps.length := by
  rw [List.filter_append,List.length_append]
  exact Nat.add_le_add (List.length_filter_le keep old) (half keep B hn steps positive)

end Erdos41.HalfOverlapWitnesses
#print axioms Erdos41.HalfOverlapWitnesses.incompatible
#print axioms Erdos41.HalfOverlapWitnesses.half
#print axioms Erdos41.HalfOverlapWitnesses.prefix_budget
