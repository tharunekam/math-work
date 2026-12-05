import ReflectionExample
import MirrorCase0
import MirrorCase1
import MirrorCase2
import MirrorCase3
import MirrorCase4
import MirrorCase5
import MirrorCase6
import MirrorCase7
import MirrorCase8

namespace Green17Bridge.ReflectionCase
theorem reflected_unsat : reflected.Unsat := by
  apply all_of_nine
  intro i
  fin_cases i
  · exact C0.checked
  · exact C1.checked
  · exact C2.checked
  · exact C3.checked
  · exact C4.checked
  · exact C5.checked
  · exact C6.checked
  · exact C7.checked
  · exact C8.checked

theorem symmetric_h4 (r : Fin 278 → Bool)
    (red : Green17Dyadic.RedFree r) (blue : Green17Dyadic.BlueFree r)
    (last : r 277=false) (penultimate : r 276=false)
    (tail : ∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k)=true)
    (sym : ∀ i : Nat, i<278 → r (Fin.ofNat 278 (277-i))=r (Fin.ofNat 278 i)) :
    Green17Dyadic.Conclusion r :=
  original_symmetric_endpoint reflected_unsat r red blue last penultimate tail sym

theorem h4_iff_asymmetric : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, Green17Dyadic.RedFree r → Green17Dyadic.BlueFree r →
    16 ≤ (Green17Dyadic.redPoints r).card → (Green17Dyadic.redPoints r).card ≤ 140 →
    r 277=false → r 276=false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k)=true) →
    (∃ i : Nat, i<278 ∧ r (Fin.ofNat 278 (277-i)) ≠ r (Fin.ofNat 278 i)) →
    Green17Dyadic.Conclusion r := by
  constructor
  · intro h r red blue lo hi b p tail _
    exact h r red blue lo hi b p tail
  · intro h r red blue lo hi b p tail
    by_cases s : ∀ i : Nat, i<278 → r (Fin.ofNat 278 (277-i))=r (Fin.ofNat 278 i)
    · exact symmetric_h4 r red blue b p tail s
    · push_neg at s
      exact h r red blue lo hi b p tail s
#print axioms reflected_unsat
#print axioms symmetric_h4
#print axioms h4_iff_asymmetric
end Green17Bridge.ReflectionCase
