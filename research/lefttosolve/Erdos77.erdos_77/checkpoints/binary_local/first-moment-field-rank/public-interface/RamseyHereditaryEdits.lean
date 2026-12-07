module
prelude
public import RamseyFieldEditDensity

@[expose] public section

namespace Erdos77FactorRigidity

open Lean.Grind Erdos77GreedyIndependence

/-- For any field-valued approximation, an induced subset has an exact fit,
with its size controlled by the number of erroneous unordered pairs.
The edge colour and every matrix diagonal entry are arbitrary. -/
theorem exists_exact_fit_subset {V K : Type} [Field K]
    (R : V → V → Bool) (M : V → V → K) (S : List V) :
    ∃ T : List V, T⊆S ∧ T.Nodup ∧
      (∀ x∈T, ∀ y∈T, x≠y → M x y=if R x y then 1 else 0) ∧
      S.length^2≤T.length*(2*errorCount R M S+S.length) := by
  classical
  let D := marked R M
  have symD (x y : V) : D x y=D y x := by
    apply decide_eq_decide.mpr
    constructor
    · rintro (h|h|h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h|h|h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have refl (x : V) : D x x=true := by simp [D,marked]
  obtain ⟨T,sub,pairs,mass⟩ := independence_edge_bound D symD refl S
  have uniq : T.Nodup := pairs.imp (fun {x y} h e => by subst y; rw [refl] at h; contradiction)
  refine ⟨T,sub,uniq,?_,?_⟩
  · have fw : T.Pairwise (fun x y => x≠y → D x y=false) :=
      pairs.imp (fun {x y} h (_ : x≠y) => h)
    have bw : T.Pairwise (fun x y => y≠x → D y x=false) :=
      pairs.imp (fun {x y} h (_ : y≠x) => (symD y x).trans h)
    intro x hx y hy ne
    have h := List.Pairwise.forall_of_forall_of_flip (R:=fun x y => x≠y → D x y=false)
      (fun _ _ e => False.elim (e rfl)) fw bw hx hy ne
    apply Classical.byContradiction
    intro wrong
    have mark : D x y=true := by simp [D,marked,wrong]
    rw [mark] at h
    contradiction
  · rw [Nat.pow_two,Nat.add_comm (2*errorCount R M S) S.length]
    exact mass

/-- Every hereditary upper bound for exact fitting matrices gives a quadratic
edit lower bound with the very same constant on the original list. -/
theorem hereditary_edit_bound {V K : Type} [Field K]
    (R : V → V → Bool) (M : V → V → K) (S : List V) (H : Nat)
    (cap : ∀ T : List V, T⊆S → T.Nodup →
      (∀ x∈T, ∀ y∈T, x≠y → M x y=if R x y then 1 else 0) → T.length≤H) :
    S.length^2 ≤ H*(2*errorCount R M S+S.length) := by
  obtain ⟨T,sub,nodup,fit,bound⟩ := exists_exact_fit_subset R M S
  exact bound.trans (Nat.mul_le_mul_right _ (cap T sub nodup fit))

end Erdos77FactorRigidity

#print axioms Erdos77FactorRigidity.exists_exact_fit_subset
#print axioms Erdos77FactorRigidity.hereditary_edit_bound
