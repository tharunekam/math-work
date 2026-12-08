import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Finset Polynomial
namespace E138Regularity.Higher

/-- On each horizontal digit slice a nonconstant ordinary polynomial can
match a prescribed high digit at no more than its actual field degree. -/
theorem nonconstant_polynomial_digit_slice_cap {p N : ℕ} [Fact p.Prime] (inside : N≤p)
    (P : Polynomial (ZMod p)) (nonconstant : 0<P.degree) (offset target : ZMod p) :
    ((univ : Finset (Fin N)).filter (fun i => P.eval ((i.val:ZMod p)+offset)=target)).card≤P.natDegree := by
  classical
  let X := (univ : Finset (Fin N)).filter (fun i => P.eval ((i.val:ZMod p)+offset)=target)
  let imagePoint (i : Fin N) : ZMod p := (i.val:ZMod p)+offset
  have injective : Function.Injective imagePoint := by
    intro i j eq
    have atField : (i.val:ZMod p)=(j.val:ZMod p) := add_right_cancel eq
    apply Fin.ext
    have atNat := congrArg ZMod.val atField
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le inside),
      Nat.mod_eq_of_lt (j.isLt.trans_le inside)] using atNat
  have within : X.image imagePoint⊆(P-Polynomial.C target).roots.toFinset := by
    intro z hz
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hz
    subst z
    apply Multiset.mem_toFinset.mpr
    exact (Polynomial.mem_roots_sub_C nonconstant).mpr (Finset.mem_filter.mp hi).2
  calc
    X.card=(X.image imagePoint).card := (Finset.card_image_of_injOn injective.injOn).symm
    _ ≤ (P-Polynomial.C target).roots.toFinset.card := Finset.card_le_card within
    _ ≤ (P-Polynomial.C target).roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots_sub_C' nonconstant

end E138Regularity.Higher
