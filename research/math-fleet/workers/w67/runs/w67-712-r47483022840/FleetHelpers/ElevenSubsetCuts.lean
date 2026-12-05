import Std

namespace FleetHelpers.ElevenSubsetCuts

/-- Additive form of inclusion–exclusion for a deletion through a common core. -/
theorem sum_cut (E kept inside degree codegree k holes deficits completions slots
    degreeConstant pairConstant keptCap insideCap : Nat)
    (hdelete : E + codegree = kept + degree + inside)
    (hdegree : degree = degreeConstant + k + holes)
    (hpair : codegree + deficits + completions = pairConstant + slots)
    (hkept : kept ≤ keptCap) (hinside : inside ≤ insideCap) :
    E + pairConstant + slots ≤ keptCap + degreeConstant + insideCap +
      k + holes + deficits + completions := by
  omega

/-- On six of eleven common low vertices the independent-set constants cancel. -/
theorem six_cut (E kept inside degree codegree k holes deficits completions slots : Nat)
    (hdelete : E + codegree = kept + degree + inside)
    (hdegree : degree = 114 + k + holes)
    (hpair : codegree + deficits + completions = 135 + slots)
    (hkept : kept ≤ 7) (hinside : inside ≤ 14) :
    E + slots ≤ k + holes + deficits + completions := by
  omega

/-- A per-state star cap pays for missing cross incidences and blank common pairs. -/
theorem star_debt (actual h k cross blank cap : Nat)
    (hcount : actual + 2*k + cross = 48+h)
    (hcap : actual ≤ cap+3*blank) :
    48+h-(2*k+cap) ≤ cross+3*blank := by
  omega

/-- The local blank/deficit/cross-hole budget limits the debt at one vertex. -/
theorem individual_debt (h cross blank I delta : Nat)
    (hbudget : h+blank+cross ≤ 4) (hblank : blank ≤ I) (hcross : cross ≤ delta) :
    cross+3*blank ≤ 3*min I (4-h) + min delta (4-h-min I (4-h)) := by
  omega

end FleetHelpers.ElevenSubsetCuts

#print axioms FleetHelpers.ElevenSubsetCuts.sum_cut
#print axioms FleetHelpers.ElevenSubsetCuts.six_cut
#print axioms FleetHelpers.ElevenSubsetCuts.star_debt
#print axioms FleetHelpers.ElevenSubsetCuts.individual_debt
