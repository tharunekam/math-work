import RamseyPaleyAllMasks
import RamseyPaleyMaskArithmetic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos77PaleyMaskCount

open Erdos77PaleyAllMasks Erdos77PaleyMaskArithmetic Erdos77PaleyPatternUnion
open Erdos77PaleyRimLists Erdos77PaleyPerfectHash
open scoped BigOperators

private theorem rim_cons {s : ℕ} (a : Fin 3) (p : Pattern s) :
    (rim (Fin.cons a p)).length = (if a=0 then 1 else 0)+(rim p).length := by
  by_cases ha : a=0
  · subst a
    simp [rim,List.finRange_succ,List.filter_map,Function.comp_def,Nat.add_comm]
  · simp [rim,List.finRange_succ,List.filter_map,Function.comp_def,ha]

private theorem sum_by_patterns (s r : ℕ) :
    (∑ p : Pattern s, pay (r+(rim p).length))=mass pay s r := by
  induction s generalizing r with
  | zero => simp [mass,rim]
  | succ s ih =>
    have localSum (a : Fin 3) : (∑ p : Pattern s, pay (r+(rim (Fin.cons a p)).length)) =
        (if a=0 then mass pay s (r+1) else mass pay s r) := by
      by_cases h : a=0
      · simpa only [rim_cons,if_pos h,←Nat.add_assoc] using ih (r+1)
      · simpa only [rim_cons,if_neg h,Nat.zero_add] using ih r
    calc
      _ = ∑ q : Fin 3 × Pattern s, pay (r+(rim (Fin.cons q.1 q.2)).length) :=
        ((Fin.consEquiv (fun _ : Fin (s+1) => Fin 3)).sum_comp
          (fun p => pay (r+(rim p).length))).symm
      _ = ∑ a : Fin 3, ∑ p : Pattern s, pay (r+(rim (Fin.cons a p)).length) :=
        Fintype.sum_prod_type _
      _ = ∑ a : Fin 3, if a=0 then mass pay s (r+1) else mass pay s r :=
        Finset.sum_congr rfl (fun a _ => localSum a)
      _ = _ := by simp [Fin.sum_univ_succ,mass]; omega

abbrev Messages (s : ℕ) := (p : Pattern s) × Message (hashRows (pairs p)) (pairs p)

/-- Exact cardinal of the type used by the injective actual-vertex encoder. -/
theorem count_all (s : ℕ) : Fintype.card (Messages s)=mass pay s 0 := by
  change Fintype.card ((p : Pattern s) × Message (hashRows (pairs p)) (pairs p))=_
  rw [Fintype.card_sigma]
  simpa only [Message,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    pay,pairs,Nat.zero_add] using sum_by_patterns s 0

end Erdos77PaleyMaskCount
#print axioms Erdos77PaleyMaskCount.count_all
