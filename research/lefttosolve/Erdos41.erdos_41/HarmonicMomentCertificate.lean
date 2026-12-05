module
prelude
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.MinMax

@[expose] public section
namespace Erdos41.HarmonicMomentCertificate

/-- Exact positive-orientation gain, represented by a numerator and a
denominator at the threshold (j/500)^3. -/
def gain (j : Nat) : Nat × Nat :=
  let t := 500*500*500
  let e := 2*(j*j*j)-t
  let den := t*t-e*e
  (min den (2*(e*e)),den)

/-- A lower integer rounding of 10^8 times one layer's rational coefficient. -/
def roundedLayer (j : Nat) : Nat :=
  let g := gain j
  let old := gain (j-1)
  let diff := g.1*old.2-old.1*g.2
  let numerator := 100000000*diff*((500-j)*(500-j))*(500+2*j)
  let denominator := g.2*old.2*2*(500*500*500-j*j*j)
  numerator/denominator

def layerSum : Nat → Nat
  | 0 => 0
  | n+1 => layerSum n + roundedLayer (397+n)

set_option maxRecDepth 8192 in
/-- All 67 individual floor operations are evaluated by the Lean kernel. -/
theorem layer_sum_exact : layerSum 67 = 5648831 := by decide

/-- The rounded lower sum suffices for a cubic logarithmic moment bound of
strictly less than 71/25: the equivalent comparison is 4·10^8 < 71·sum. -/
theorem strict_threshold : 4*100000000 < 71*layerSum 67 := by
  rw [layer_sum_exact]
  decide

end Erdos41.HarmonicMomentCertificate
#print axioms Erdos41.HarmonicMomentCertificate.layer_sum_exact
#print axioms Erdos41.HarmonicMomentCertificate.strict_threshold
