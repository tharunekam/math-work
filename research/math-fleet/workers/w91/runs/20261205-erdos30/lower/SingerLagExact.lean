import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.NormNum

namespace W91.SingerLagExact

/-- The two transport envelopes at the endpoints of the common deficit budget. -/
def transportAt (H : ℚ) (far : Bool) (δ c : ℚ) (j : ℕ) : ℚ :=
  let e := δ+H
  let b := (j:ℚ)+1/2-c
  if j=1 then 2*e else
    if far then
      2*e*(1-b+((List.range (j-1)).map (fun i =>
        let s := ((i+2:ℕ):ℚ)
        c*s/(s/2-H)+b*s/(s/2-c-H))).sum)
    else 2*e*(1+b*(1/(c-1/2-e)-1))

def transport : Bool → ℚ → ℚ → ℕ → ℚ := transportAt (1/20000000)

private def weighted (f : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | x::xs, j => x*f j + weighted f xs (j+1)

def totalErrorAt (H δ c : ℚ) (upper : List ℚ) : ℚ :=
  max (weighted (transportAt H false δ c) upper 1)
      (weighted (transportAt H true δ c) upper 1)

def totalError : ℚ → ℚ → List ℚ → ℚ := totalErrorAt (1/20000000)

def tenMagnitudes : List ℚ :=
  [69759/100,59847/100,1911/4,8773/25,23337/100,6823/50,3267/50,557/25,4]

private def checksRoots : List ℕ → List ℚ → Bool
  | a::b::xs, z::zs =>
    decide (0≤z ∧ ((a:ℚ)^2+(a:ℚ)*b+(b:ℚ)^2)≤z^2) && checksRoots (b::xs) zs
  | [_], [] => true
  | _, _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
/-- Each coefficient used in the exact ten-point test bounds its square root above. -/
theorem ten_magnitude_checks :
    checksRoots [427,378,312,238,165,102,53,20,4,0] tenMagnitudes = true := by
  first
  | norm_num [tenMagnitudes, checksRoots]
  | decide +kernel

theorem rational_sqrt_three_lower : (433/250:ℚ)^2<3 := by norm_num

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
/-- The nine-point optional transport estimate is strictly negative. -/
theorem nine_upper_negative :
    (9:ℚ) - 144/(3*(22/7)) +
        6*(22/7)*totalError (1/14000) (7/12) [15,13,11,9,7,5,3,1] < -1/10 := by
  first
  | decide +kernel
  | norm_num [totalError, totalErrorAt, tenMagnitudes, weighted, transportAt,
      max_def, List.range_succ, List.sum_cons]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
/-- Rational certification of the optimized finite ten-point bound. -/
theorem ten_upper_negative :
    (446:ℚ) - 2*(427+378+312+238+165+102+53+20+4)*(433/250)/(176/21) +
        2*(176/21)*totalError (1/10000) (7/12) tenMagnitudes < -6 := by
  first
  | decide +kernel
  | norm_num [totalError, totalErrorAt, tenMagnitudes, weighted, transportAt,
      max_def, List.range_succ, List.sum_cons]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
/-- The larger cell width covers mean lattice spacing at least 250,000. -/
theorem ten_effective_upper_negative :
    (446:ℚ) - 2*(427+378+312+238+165+102+53+20+4)*(433/250)/(176/21) +
        2*(176/21)*totalErrorAt (1/500000) (1/10000) (7/12) tenMagnitudes < -(12129/10000) := by
  first
  | decide +kernel
  | norm_num [totalError, totalErrorAt, tenMagnitudes, weighted, transportAt,
      max_def, List.range_succ, List.sum_cons]

end W91.SingerLagExact
