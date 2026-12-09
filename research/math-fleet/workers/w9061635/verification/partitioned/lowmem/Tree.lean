prelude
import Modular

namespace ModularSearch

abbrev holds (i k a : Nat) :=
  reject RecordSearch.cap (RecordSearch.allowed.drop i) k a = true

theorem branches (i k a p : Nat)
    (hp : RecordSearch.allowed.drop i = p :: RecordSearch.allowed.drop (i+1))
    (includePrime : holds (i+1) k (a*p))
    (excludePrime : holds (i+1) (k+1) a) : holds i (k+1) a := by
  change reject _ (RecordSearch.allowed.drop i) _ _ = true
  rw [hp, reject]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨includePrime,excludePrime⟩

end ModularSearch
