prelude
import Support26407BCDEBeyondTailValuation
import Support26407BCDEBeyondExactBinary
import Support26407BCDEBeyondFortyTwo

namespace Support26407BCDEBeyondPhysicalPowers
open Repeated41TailEulerOvershoot Support26407PredecessorForcing
open Support26407BCDEFullChain Support26407BCDEBeyondTailValuation

private theorem binary_pair {V : List Nat} {a b seed p q m : Nat}
    (h : Support V (2^a) (41^b) seed) (coreIn : core ⊆ V) (pIn : p ∈ V) (qIn : q ∈ V)
    (nd : (core++[p]++[q]).Nodup)
    (val : 2^m ∣ numerator (core++[p]++[q])) : m + (V.length-36) ≤ a := by
  have fact := ordinary_numerator h nd (add_known (add_known coreIn pIn) qIn) val
  have card : (core++[p]++[q]).length = 36 := by rfl
  rw [card] at fact
  apply Classical.byContradiction
  intro low
  have ord : a+1 ≤ m+(V.length-36) := by omega
  exact (Support26407BCDEBeyondExactBinary.exact_binary h).2
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 ord) fact)

/-- Necessary simultaneous constraints for the physical exceptional powers on
the BCDE row, with the exponent of two as the specified binary seed. -/
theorem from_initial {V : List Nat} {a b : Nat} (h : Support V (2^a) (41^b) a)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) :
    42 ≤ V.length ∧ V.length + 198 ≤ a ∧ 242 ≤ a ∧ 21 ≤ b ∧
      2^a ∣ numerator V ∧ ¬2^(a+1) ∣ numerator V := by
  have n := Support26407BCDEBeyondFortyTwo.from_initial h initial absent
  have bmin := (Support26407BCDEBeyondTailValuation.from_initial h initial absent).2
  have ⟨_,known,_,alts⟩ := Support26407BCDEBeyondFivePairs.from_initial h initial absent
  have big : V.length + 198 ≤ a := by
    rcases alts with ⟨p,_,_,⟨q,_⟩|⟨_,q⟩⟩ | ⟨_,p,_,⟨q,_⟩|⟨_,q⟩⟩ | ⟨_,_,p,q⟩
    · have base := binary_pair (m:=238) h known p q (by decide +kernel) (by decide +kernel)
      omega
    · have base := binary_pair (m:=239) h known p q (by decide +kernel) (by decide +kernel)
      omega
    · have base := binary_pair (m:=250) h known p q (by decide +kernel) (by decide +kernel)
      omega
    · have base := binary_pair (m:=245) h known p q (by decide +kernel) (by decide +kernel)
      omega
    · have base := binary_pair (m:=234) h known p q (by decide +kernel) (by decide +kernel)
      omega
  have seed := h.binaryCongruence
  exact ⟨n,big,by omega,bmin,Support26407BCDEBeyondExactBinary.exact_binary h⟩

#print axioms from_initial
end Support26407BCDEBeyondPhysicalPowers
