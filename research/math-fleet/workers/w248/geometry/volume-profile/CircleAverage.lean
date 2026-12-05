import ProfileTransfer

namespace SignedSphereProfile.CircleAverage

/-- Integer upper bounds for each positive hypergeometric summand and its
partial sum. Units are one trillionth, with each division rounded upwards. -/
def circleSeries : Nat → Nat × Nat
  | 0 => (1000000000000, 1000000000000)
  | k+1 =>
    let last := circleSeries k
    let num := (64*k+25)^2*1600
    let den := (64*(k+1))^2*1681
    let top := (last.1*num+den-1)/den
    (top,last.2+top)

set_option maxRecDepth 3000 in
theorem positive_series_enclosure :
    100000 * (81*(circleSeries 120).2+1600*(circleSeries 120).1) <
      140737 * 1000000000000 * 81 := by decide

theorem rational_prefactor :
    (9:Nat)^25*1000000^32 < 41^25*305855^32 := by decide

private def cubicCoefficients (m : Int) : Int × Int × Int × Int :=
  let s : Int := 100000
  let a : Int := 33827
  let b : Int := 37686
  let l : Int := 291644
  let c : Int := 11520
  let d : Int := 13070
  (a*s^2-(l-m*a)*c*s,
   -b*s^2+(l-m*a)*d*s-2*m*b*c*s-5*b*c^2,
   2*m*b*d*s+10*b*c*d,
   -5*b*d^2)

private def value (m j : Int) : Int :=
  let (a,b,c,d) := cubicCoefficients m
  512*a+64*j*b+8*j^2*c+j^3*d

private def slope (m j : Int) : Int :=
  let (_,b,c,d) := cubicCoefficients m
  64*b+16*j*c+3*j^2*d

/-- Four Bernstein coefficients on each of four adjacent subintervals,
scaled by positive integers, for each of the two cubics. -/
theorem bernstein_enclosure : ∀ m : Fin 2, ∀ j : Fin 4,
    let x : Int := Int.ofNat j.val
    let b : Int := Int.ofNat m.val
    0 < value b x ∧ 0 < 3*value b x+slope b x ∧
    0 < 3*value b (x+1)-slope b (x+1) ∧ 0 < value b (x+1) := by decide

def earlyWeights : List Nat :=
  [1106741, 1105838, 1104847, 1103761, 1102575, 1101280, 1099870, 1098339, 1096681, 1094890, 1092963, 1090896, 1088687, 1086335, 1083843, 1081214, 1078454, 1075572, 1072577, 1069483, 1066307, 1063065, 1059777, 1056464, 1053147]

def lateWeights : List Nat :=
  [1108308, 1107562, 1106741, 1105838, 1104847, 1103761, 1102575, 1101280, 1099870, 1098339, 1096681, 1094890, 1092963, 1090896, 1088687, 1086335, 1083843, 1081214, 1078454, 1075572, 1072577, 1069483, 1066307, 1063065, 1059777, 1056464, 1053147]

theorem strict_early_26 {x u v y : Nat} (occupied : 0 < x)
    (pack : 606 * x ≤ 233 * u) (steps : Chain 1000000 earlyWeights u v)
    (boundary : 997 * v ≤ 20000 * y) : x < y := by
  exact compare_occupied_ranks pack steps boundary (by decide) occupied

theorem strict_late_31 {x u v y : Nat} (occupied : 0 < x)
    (pack : 87835 * x ≤ 39304 * u) (steps : Chain 1000000 lateWeights u v)
    (boundary : 997 * v ≤ 20000 * y) : x < y := by
  exact compare_occupied_ranks pack steps boundary (by decide) occupied

end SignedSphereProfile.CircleAverage
#print axioms SignedSphereProfile.CircleAverage.positive_series_enclosure
#print axioms SignedSphereProfile.CircleAverage.rational_prefactor
#print axioms SignedSphereProfile.CircleAverage.bernstein_enclosure
#print axioms SignedSphereProfile.CircleAverage.strict_early_26
#print axioms SignedSphereProfile.CircleAverage.strict_late_31
