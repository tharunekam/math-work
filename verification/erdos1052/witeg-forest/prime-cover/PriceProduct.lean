module
prelude
public import NumericLevelPrice
@[expose] public section
namespace WitegPruneArithmetic

theorem terminalProduct_combine (F : Nat → Rat) (P : List Nat → Rat)
    (nilP : P [] = 1) (consP : ∀ a l, P (a::l) = F a * P l)
    (factorF : ∀ a, (ceiling a).value = F a) (L : Nat) (ps : List Nat) (r : Rat) :
    terminalProduct L ps r = r * P (ps.filter (fun p => decide (L≤p))) := by
  induction ps generalizing r with
  | nil => simp only [terminalProduct, List.foldl_nil,List.filter_nil,nilP,Rat.mul_one]
  | cons p ps ih =>
    by_cases h : L≤p
    · simp only [terminalProduct,List.foldl_cons,if_pos h,List.filter_cons,
        decide_eq_true h,if_true,consP]
      change terminalProduct L ps (r*(ceiling p).value) = _
      rw [ih,factorF,Rat.mul_assoc]
    · simp only [terminalProduct,List.foldl_cons,if_neg h,List.filter_cons,decide_eq_false h]
      exact ih r

end WitegPruneArithmetic
