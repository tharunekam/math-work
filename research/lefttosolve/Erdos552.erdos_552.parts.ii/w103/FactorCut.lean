import DegreeThreshold
import ExpansionThreshold
import FactorArithmetic
import Init.Data.Nat.Sqrt.Lemmas

namespace Erdos552.FactorCut

/-- For sets of total size at least two, turn the elementary cut incidence
bounds and component-size census into Tutte's prescribed-degree inequality. -/
theorem largeCut {n c d b s t : Nat} (large : 2 ≤ s+t) (size : s+t ≤ n)
    (near : n ≤ (d+c)^2) (scale : 45*c+240 < d)
    (mix : (4*b+2) + (3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (parts : List Nat) (pos : ∀ a ∈ parts, 0<a) (total : s+t+parts.sum=n)
    (unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ s+t+L.sum ∧ d*d*L.sum ≤ g*(d+L.sum))
    (representatives : ∃ g : Nat, parts.length+g ≤ n ∧
      d*d*parts.length ≤ g*(d+parts.length))
    (q : Nat) (odd : q ≤ parts.length)
    (e fS fT r : Int) (lowerS : (s:Int) ≤ fS) (upperT : fT ≤ (b:Int)*t)
    (nonneg : 0 ≤ r) (sumDeg : (d:Int)*t-e ≤ r)
    (codeg : e*e ≤ (s:Int)*(e+(t:Int)*(t-1))) :
    0 ≤ fS+r-fT-q := by
  have components : 2*q ≤ s+t := by
    by_cases multiple : 2 ≤ parts.length
    · have h := ExpansionThreshold.componentBound parts multiple pos total
        (ExpansionThreshold.threshold scale near) unions representatives
      omega
    · omega
  have chooseP : ∃ p : Nat, s < (2*b+1)*t → s ≤ p*p ∧ p+(4*b+2) ≤ d := by
    by_cases h : s < (2*b+1)*t
    · obtain ⟨p, hp, hd⟩ := DegreeThreshold.cutSquare size (Nat.le_of_lt h) near mix
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun z => False.elim (h z)⟩
  obtain ⟨p, hp⟩ := chooseP
  apply FactorArithmetic.tutteCut s t e q d b p fS fT r (by omega) (by omega)
    (by omega) lowerS upperT nonneg sumDeg codeg
  intro h
  have castProd : (((2*b+1)*t : Nat) : Int) = (2*(b:Int)+1)*t := by simp
  have hs : s < (2*b+1)*t := by omega
  obtain ⟨sq, bound⟩ := hp hs
  have castSq : ((p*p : Nat) : Int) = (p:Int)*p := by simp
  exact ⟨by omega, by omega, by omega⟩

/-- The square-root schedule has a fixed loss. Past an explicit threshold
it is positive, even and has a bounded deletion demand at every vertex. -/
theorem scheduledDemands (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    let d := n.sqrt-c
    let k := 2*((n.sqrt-c-1)/2)
    let C := c+1
    let b := 2*C+4
    0 < k ∧ k%2=0 ∧ n ≤ (d+C)^2 ∧ 45*C+240 < d ∧
      (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2)) ≤ d ∧
      ∀ a : Nat, d ≤ a → a*(d-1)<n → 1 ≤ a-k ∧ a-k ≤ b := by
  let C := c+1
  let b := 2*C+4
  let m := (C+2)^2 + (45*C+241) + (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2))
  refine ⟨(m+c)^2, ?_⟩
  intro n hn
  have room : m+c ≤ n.sqrt := by
    by_cases yes : m+c ≤ n.sqrt
    · exact yes
    · have ht := Nat.mul_self_le_mul_self (show n.sqrt.succ ≤ m+c by omega)
      have low := Nat.lt_succ_sqrt n
      simp [Nat.pow_two] at hn
      omega
  let d := n.sqrt-c
  let k := 2*((n.sqrt-c-1)/2)
  have dm : m ≤ d := by dsimp [d]; omega
  have near : n ≤ (d+C)^2 := by
    have eq : d+C = n.sqrt.succ := by dsimp [d,C]; omega
    rw [eq, Nat.pow_two]
    exact Nat.le_of_lt (Nat.lt_succ_sqrt n)
  have thick : (C+2)^2 ≤ d := by dsimp [m] at dm; omega
  have limit : 45*C+240 < d := by dsimp [m] at dm; omega
  have enough : (4*b+2)+(3*(2*b+1)+1)*(C+(4*b+2)) ≤ d := by dsimp [m] at dm; omega
  change 0<k ∧ k%2=0 ∧ n ≤ (d+C)^2 ∧ 45*C+240 < d ∧ _ ∧ _
  have margin : k+1 ≤ d ∧ d ≤ k+2 := by change 2*((d-1)/2)+1 ≤ d ∧ d ≤ 2*((d-1)/2)+2; omega
  refine ⟨by omega, by dsimp [k]; omega, near, limit, enough, ?_⟩
  intro a low path
  have cap := DegreeThreshold.degreeUpper near path thick
  change 1 ≤ a-k ∧ a-k ≤ b
  dsimp [b]
  omega

#print axioms largeCut
#print axioms scheduledDemands

end Erdos552.FactorCut
