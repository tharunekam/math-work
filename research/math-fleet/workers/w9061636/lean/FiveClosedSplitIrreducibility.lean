import FiveClosedSplitModule
import FiveTranslationIrreducibility

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5] [IsAlgClosed k]
    (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p)

/-- The actual split residue quotient has no line invariant under
both local inertia operators in residual characteristic greater than five. -/
theorem closed_split_no_invariant_line (large : 5 < p)
    (i : k) (square : i ^ 2 = -1)
    (W : Submodule (ZMod p) (closedSplitModule k p a))
    (dimension : Module.finrank (ZMod p) W = 1)
    (wild_stable : ∀ v ∈ W, closedSplitWildOperator k p a v ∈ W)
    (tame_stable : ∀ v ∈ W, closedSplitTameOperator k p a i square v ∈ W) : False := by
  let T := closedSplitWildOperator k p a
  let Q := closedSplitTameOperator k p a i square
  have square_action (v : closedSplitModule k p a) : Q (Q v) = -v :=
    DFunLike.congr_fun (closed_split_tame_square k p a i square) v
  have inverse : Function.LeftInverse (fun v => -Q v) Q := by
    intro v
    rw [square_action, neg_neg]
  have bijective : Function.Bijective Q := ⟨inverse.injective, fun v =>
    ⟨-Q v, by rw [map_neg, square_action, neg_neg]⟩⟩
  let equivalence := LinearEquiv.ofBijective Q bijective
  have norm (v : closedSplitModule k p a) :
      T (T (T (T v))) + T (T (T v)) + T (T v) + T v + v = 0 :=
    DFunLike.congr_fun (closed_split_wild_norm k p a) v
  have reverse (v : closedSplitModule k p a) : T (equivalence (T v)) = equivalence v :=
    DFunLike.congr_fun (closed_split_operator_reverse k p a i square) v
  have five : (5 : ZMod p) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 5 p).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 5) divides
    omega
  have : Nontrivial W :=
    Module.nontrivial_of_finrank_pos (by rw [dimension]; decide)
  obtain ⟨w, nonzero⟩ := exists_ne (0 : W)
  have in_module : (w : closedSplitModule k p a) ≠ 0 :=
    fun equal => nonzero (Subtype.ext equal)
  obtain ⟨wild_scalar, wild_eigenvector⟩ :=
    exists_smul_eq_of_finrank_eq_one dimension nonzero
      (⟨T w.val, wild_stable _ w.property⟩ : W)
  obtain ⟨tame_scalar, tame_eigenvector⟩ :=
    exists_smul_eq_of_finrank_eq_one dimension nonzero
      (⟨Q w.val, tame_stable _ w.property⟩ : W)
  exact BealCM.five_translation_no_eigenline five T equivalence norm reverse
    in_module wild_scalar tame_scalar
    (congrArg Subtype.val wild_eigenvector).symm
    (congrArg Subtype.val tame_eigenvector).symm

#print axioms closed_split_no_invariant_line

end
end BealCM.FiveFibre.CommonOpen
