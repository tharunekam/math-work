import Std

namespace MO460505.SixFullSaturation

theorem lightSaturation {adjacent active repeated : Nat}
    (demand : 55 ≤ adjacent) (available : active ≤ 39)
    (count : adjacent = active + repeated) (pairBound : repeated ≤ 16) :
    adjacent = 55 ∧ active = 39 ∧ repeated = 16 := by omega

theorem fourMixedPairs {mixed : Nat} (maximum : mixed ≤ 4)
    (saturated : 16 ≤ 12 + mixed) : mixed = 4 := by omega

theorem atLeastTwoLightNeighbours {lights maxima heavies : Nat}
    (degree : lights + maxima + heavies = 27)
    (maxBound : maxima ≤ 5) (heavyBound : heavies ≤ 20) : 2 ≤ lights := by omega

theorem oneMaximumMixedBound {l h : Nat} (slots : l+h ≤ 3) : l*h ≤ 2 := by
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases c with c | c | c | c <;> subst l <;> simp_all <;> omega

def mixedEdges : List (Nat × Nat) → Nat
  | [] => 0
  | a :: tail => a.1*a.2 + mixedEdges tail

theorem internalHostCapacity (xs : List (Nat × Nat))
    (slots : ∀ a ∈ xs, a.1 = 0 ∨ a.1+a.2 ≤ 3) :
    mixedEdges xs ≤ 2*xs.length := by
  induction xs with
  | nil => simp [mixedEdges]
  | cons a xs ih =>
    have head := slots a (by simp)
    have tail := ih (fun x hx => slots x (by simp [hx]))
    have b : a.1*a.2 ≤ 2 := by
      rcases head with z | s
      · simp [z]
      · exact oneMaximumMixedBound s
    simp only [mixedEdges, List.length_cons]
    omega

theorem noSignedHyperplane {t p q e : Nat} (other : List (Nat × Nat))
    (hosts : p = 10 + other.length)
    (slots : ∀ h ∈ other, h.1 = 0 ∨ h.1+h.2 ≤ 3)
    (heavyLight : 2*t ≤ 4 + mixedEdges other)
    (pivot : e ≤ 1) (weight : 33+3*t+12*e = 3*(p+q+8)) : False := by
  have capacity := internalHostCapacity other slots
  omega

theorem heavyPairDefect {mixed heavy light : Nat}
    (lightDegree : 55+mixed+2*light = 117)
    (heavyDegree : 105+mixed+2*heavy = 567)
    (required : 6 ≤ light) (bound : heavy ≤ 210) :
    206 ≤ heavy ∧ heavy + (10-light) = 210 ∧ light ≤ 10 := by omega

end MO460505.SixFullSaturation

#print axioms MO460505.SixFullSaturation.lightSaturation
#print axioms MO460505.SixFullSaturation.fourMixedPairs
#print axioms MO460505.SixFullSaturation.atLeastTwoLightNeighbours
#print axioms MO460505.SixFullSaturation.oneMaximumMixedBound
#print axioms MO460505.SixFullSaturation.internalHostCapacity
#print axioms MO460505.SixFullSaturation.noSignedHyperplane
#print axioms MO460505.SixFullSaturation.heavyPairDefect
