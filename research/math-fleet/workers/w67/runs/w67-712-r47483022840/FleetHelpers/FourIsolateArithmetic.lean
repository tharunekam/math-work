prelude
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.List.Basic

namespace FleetHelpers.FourIsolateArithmetic

/-- Saturation of the total and the mixed contribution forces both pure caps. -/
theorem saturated_partition (e₀ e₁ e₂ e₃ mixed cap₀ cap₃ : Int)
    (total : e₀ + e₁ + e₂ + e₃ = mixed + cap₀ + cap₃)
    (mixedBound : 2 * (e₁ + e₂) ≤ 2 * mixed)
    (firstCap : e₀ ≤ cap₀) (lastCap : e₃ ≤ cap₃) :
    e₀ = cap₀ ∧ e₃ = cap₃ ∧ e₁ + e₂ = mixed := by omega

/-- The four-isolate ordinary degree identities determine all four strata. -/
theorem ordinary_strata (e₀ e₁ e₂ e₃ : Int)
    (total : e₀ + e₁ + e₂ + e₃ = 218)
    (mixed : 2 * (e₁ + e₂) ≤ 280)
    (supportCap : e₀ ≤ 75) (isolateCap : e₃ ≤ 3)
    (isolateDegrees : e₁ + 2 * e₂ + 3 * e₃ = 184) :
    e₀ = 75 ∧ e₁ = 105 ∧ e₂ = 35 ∧ e₃ = 3 := by omega

/-- A vertex's internal degree follows from its mixed codegree incidences. -/
theorem support_degree (ordinary inside mixed link : Int)
    (total : inside + mixed + link = ordinary)
    (mixedIncidences : mixed + 2 * link = 28) :
    inside = ordinary - 28 + link := by omega

/-- General two-stratum identities for an isolated vertex. -/
theorem isolate_strata (degree internal first second incidences : Int)
    (total : first + second + internal = degree)
    (mixed : 2 * first + second = incidences) :
    first = incidences - degree + internal ∧
    second = 2 * degree - incidences - 2 * internal := by omega

theorem isolate_strata_four (g first second : Int)
    (total : first + second + g = 46)
    (mixed : 2 * first + second = 70) :
    first = 24 + g ∧ second = 22 - 2 * g := by omega

/-- The maximum ten-point ordinary count bounds the distinguished link degree. -/
theorem distinguished_link (linkDegree linkSize : Int)
    (deletionBound : 102 - (19 + linkSize + (7 - linkDegree)) ≤ 75) :
    linkDegree ≤ linkSize - 1 := by omega

/-- Fork incidence on the support is fixed by ordinary and hole incidence. -/
theorem support_forks (forks linkSize holes : Int)
    (partition : forks + (19 + linkSize) + holes = 36)
    (lower : 4 ≤ holes) (upper : holes ≤ 6) :
    11 - linkSize ≤ forks ∧ forks ≤ 13 - linkSize := by omega

/-- Forks involving one isolated vertex and two supported vertices. -/
theorem isolated_forks (g second forks : Int)
    (mixedOrdinary : second = 22 - 2 * g)
    (partition : forks + (3 - g) + (30 - second) = 32) :
    forks = 21 - g := by omega

end FleetHelpers.FourIsolateArithmetic

#print axioms FleetHelpers.FourIsolateArithmetic.saturated_partition
#print axioms FleetHelpers.FourIsolateArithmetic.ordinary_strata
#print axioms FleetHelpers.FourIsolateArithmetic.support_degree
#print axioms FleetHelpers.FourIsolateArithmetic.isolate_strata
#print axioms FleetHelpers.FourIsolateArithmetic.isolate_strata_four
#print axioms FleetHelpers.FourIsolateArithmetic.distinguished_link
#print axioms FleetHelpers.FourIsolateArithmetic.support_forks
#print axioms FleetHelpers.FourIsolateArithmetic.isolated_forks
