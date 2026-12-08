module
prelude
public import RamseyFactorRigidity
public import RamseyErrorCounting

@[expose] public section

namespace Erdos77FactorRigidity

open Lean.Grind Erdos77Universality Erdos77GreedyIndependence

/-- Mark an off-diagonal pair if either oriented scalar entry is wrong.
Loops are included to make the corresponding degrees closed. -/
noncomputable def marked {V K : Type} [Field K] (R : V → V → Bool)
    (M : V → V → K) (x y : V) : Bool :=
  @decide (x=y ∨ M x y≠(if R x y then 1 else 0) ∨ M y x≠(if R y x then 1 else 0)) (Classical.propDecidable _)

noncomputable def errorCount {V K : Type} [Field K] (R : V → V → Bool)
    (M : V → V → K) (S : List V) : Nat := edges (marked R M) S

/-- Every finite two-coloured graph with homogeneous sets of size at most k
and every r-factor matrix over any field obey this exact edit-density bound.
The diagonal is completely free and each wrong unordered pair counts once. -/
theorem any_field_edit_density {V K : Type} [Field K] (R : V → V → Bool) (sym : ∀ x y,R x y=R y x)
    (M : V → V → K) (r k : Nat) (rank : FactorRankAtMost r M) (S : List V)
    (cap : ∀ c T, Mono R c S T → T.length≤k) :
    S.length^2 ≤ (r+k*2^r)*(2*errorCount R M S+S.length) := by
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
  obtain ⟨P,sub,pairs,edge⟩ := independence_edge_bound D symD refl S
  have uniq : P.Nodup := pairs.imp (fun {x y} h e => by subst y; rw [refl] at h; contradiction)
  have fw : P.Pairwise (fun x y => x≠y → D x y=false) := pairs.imp (fun {x y} h (_ : x≠y) => h)
  have bw : P.Pairwise (fun x y => y≠x → D y x=false) := pairs.imp (fun {x y} h (_ : y≠x) => (symD y x).trans h)
  have fit (x : V) (hx : x∈P) (y : V) (hy : y∈P) (ne : x≠y) : M x y=if R x y then 1 else 0 := by
    have clean := List.Pairwise.forall_of_forall_of_flip (R:=fun x y => x≠y → D x y=false)
      (fun _ _ e => False.elim (e rfl)) fw bw hx hy ne
    apply Classical.byContradiction
    intro bad
    have mark : D x y=true := by simp [D,marked,bad]
    rw [mark] at clean
    contradiction
  have bound := exact_order R sym M r k rank P uniq (fun c T mono =>
    cap c T ⟨mono.distinct,fun _ h => sub (mono.supported h),mono.pairs⟩) fit
  rw [Nat.pow_two,Nat.add_comm (2*errorCount R M S) S.length]
  exact Nat.le_trans edge (Nat.mul_le_mul_right _ bound)

end Erdos77FactorRigidity

#print axioms Erdos77FactorRigidity.any_field_edit_density
