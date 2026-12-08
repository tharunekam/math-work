import Support53791CatalogueCore
import Support53791CatalogueHints

namespace Erdos1052.Support53791.Catalogue

def hintAccepts (ps : List Nat) (n : Nat) : Bool :=
  let p := n-1
  if p ≤ 18128 then true else
  let v := hint p
  if v%2=0 then ps[v/2]? == some p
  else let d := v/2
       decide (1<d ∧ d<p ∧ p%d=0)

theorem hint_mem {ps : List Nat} {p : Nat} (large : 18128 < p) (prime : NoProperDivisor p)
    (ok : hintAccepts ps (p+1) = true) : p ∈ ps := by
  simp only [hintAccepts, Nat.add_sub_cancel, if_neg (Nat.not_le_of_lt large)] at ok
  split at ok
  · exact List.mem_of_getElem? (beq_iff_eq.mp ok)
  · have h := of_decide_eq_true ok
    exact False.elim (prime _ h.1 h.2.1 (Nat.dvd_of_mod_eq_zero h.2.2))

end Erdos1052.Support53791.Catalogue
