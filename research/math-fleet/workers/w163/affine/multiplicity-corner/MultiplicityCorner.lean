import Mathlib

namespace W163.MultiplicityCorner

theorem referenceComparison (u v r : Bool)
    (hu : (u ^^ r) = false) (hv : (v ^^ r) = false) :
    (u ^^ v) = false := by
  revert hu hv
  cases u <;> cases v <;> cases r <;> decide

theorem referenceIff (u v r : Bool) :
    ((u ^^ r) = false ∧ (v ^^ r) = false) ↔ (u = r ∧ v = r) := by
  cases u <;> cases v <;> cases r <;> decide

theorem quadraticSplit (b c : ℝ) :
    b*(b-1)/8+c*(c-1)/8+b*c/4 = (b+c)*(b+c-1)/8 := by ring

theorem quadraticInductionStep (b c db dc da : ℝ)
    (hb : db ≤ b*(b-1)/8) (hc : dc ≤ c*(c-1)/8)
    (ha : da ≤ db+dc+b*c/4) :
    da ≤ (b+c)*(b+c-1)/8 := by
  rw [← quadraticSplit b c]
  linarith

theorem correctionMonotone (s r0 r j d k : ℝ)
    (hr : r0 ≤ r) (hd : d ≤ j) (hk : 0 ≤ k) :
    s-r-(j-d)-k ≤ s-r0 := by linarith

theorem stabilitySum (total single large bound : ℝ)
    (h : bound ≤ (total-single-large)/4+(6/25)*large) :
    bound ≤ total/4-single/4-large/100 := by linarith

#print axioms referenceComparison
#print axioms referenceIff
#print axioms quadraticSplit
#print axioms quadraticInductionStep
#print axioms correctionMonotone
#print axioms stabilitySum

end W163.MultiplicityCorner
