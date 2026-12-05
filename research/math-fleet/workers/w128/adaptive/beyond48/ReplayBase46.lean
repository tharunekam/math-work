import Classification46
import Dual32

namespace FourTermInterval.AffineCover.Classification46

theorem checkedLeaf {yes no : List Nat} (t : Certificate)
    (verified : fastCheck 45 23 bankWith32 t yes no = true) : Branch yes no :=
  fromUpper (branch_leaf t verified) (bankWith32_sound (fun _ => Dual32.upperBound))

theorem exception0 {yes no : List Nat}
    (verified : Exception45.prefix0.all (fun i => yes.contains i) = true) : Branch yes no :=
  byPrefix0 (fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp verified i hi))

theorem exception1 {yes no : List Nat}
    (verified : Exception45.prefix1.all (fun i => yes.contains i) = true) : Branch yes no :=
  byPrefix1 (fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp verified i hi))

end FourTermInterval.AffineCover.Classification46
