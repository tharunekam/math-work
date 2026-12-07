prelude
import W868Draft.SatProfiles

namespace W868.SatProfiles

/-- The registry lists the four independent classes in nondecreasing size. -/
def classAtLeastFive (p : Profile) : Bool := decide (5 ≤ p.1.2.2.2)

theorem classAtLeastFive_counts :
    ((registry 11).filter classAtLeastFive).length = 11 ∧
    ((registry 12).filter classAtLeastFive).length = 7 ∧
    ((registry 13).filter classAtLeastFive).length = 11 := by decide

theorem surviving_counts :
    ((registry 11).filter (fun p => !classAtLeastFive p)).length = 14 ∧
    ((registry 12).filter (fun p => !classAtLeastFive p)).length = 4 ∧
    ((registry 13).filter (fun p => !classAtLeastFive p)).length = 4 := by decide

end W868.SatProfiles

#print axioms W868.SatProfiles.classAtLeastFive_counts
#print axioms W868.SatProfiles.surviving_counts
