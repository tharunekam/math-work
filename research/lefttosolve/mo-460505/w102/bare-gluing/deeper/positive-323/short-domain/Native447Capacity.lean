import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native447

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- These signed requirements force 28 original-coordinate points into marked plane 11. -/
def obstruction : Certificate where
  original := [(263,281), (136,108)]
  families := [⟨447,1469,447,2084⟩, ⟨467,0,467,598⟩]
  seed := [(11,0), (11,1916), (11,27), (11,5), (11,58), (11,135), (11,138)]
  links := [((11,642),(11,625)), ((11,642),(11,177)), ((11,642),(11,143)), ((11,642),(11,84)), ((11,642),(11,12)), ((11,642),(11,1756)), ((11,642),(11,1509)), ((11,642),(11,1272)), ((11,642),(11,870)), ((11,642),(11,724)), ((11,642),(11,704)), ((11,413),(11,887)), ((11,115),(11,1972)), ((11,115),(11,1726)), ((11,115),(11,287)), ((11,115),(11,278)), ((11,115),(11,192))]
  steps := [.join 11 ⟨0,1916,1363,1469,642⟩,
    .transfer (11,642) (11,625),
    .transfer (11,642) (11,177),
    .transfer (11,642) (11,143),
    .transfer (11,642) (11,84),
    .transfer (11,642) (11,12),
    .transfer (11,642) (11,1756),
    .transfer (11,642) (11,1509),
    .transfer (11,642) (11,1272),
    .transfer (11,642) (11,870),
    .transfer (11,642) (11,724),
    .transfer (11,642) (11,704),
    .join 11 ⟨27,625,467,0,413⟩,
    .transfer (11,413) (11,887),
    .join 11 ⟨177,413,263,281,195⟩,
    .join 11 ⟨143,195,136,108,115⟩,
    .transfer (11,115) (11,1972),
    .transfer (11,115) (11,1726),
    .transfer (11,115) (11,287),
    .transfer (11,115) (11,278),
    .transfer (11,115) (11,192)]
  terminal := .capacity 11 [0, 5, 27, 58, 135, 138, 1916, 642, 625, 177, 143, 84, 12, 1756, 1509, 1272, 870, 724, 704, 413, 887, 195, 115, 1972, 1726, 287, 278, 192]

theorem obstruction_checked : obstruction.checked = true := by decide

theorem short467_excludes_sum447 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ obstruction.original, D v.1 = v.2)
    (seed : ∀ v ∈ obstruction.seed, Member I planes v)
    (links : ∀ e ∈ obstruction.links, Member I planes e.1 ↔ Member I planes e.2)
    (capacity : obstruction.terminal.premise I planes)
    (short467 : D 467 = 0) : D 447 ≠ 1469 := by
  intro sum447
  refine checked_excludes I D C E planes obstruction obstruction_checked original ?_ seed links capacity
  intro o present
  change o ∈ [⟨447,1469,447,2084⟩, ⟨467,0,467,598⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact sum447
  · have last := List.mem_singleton.mp h
    subst o
    exact short467

theorem exclude_sum447_of_native_carriers {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ obstruction.original, D v.1 = v.2)
    (seed : ∀ v ∈ obstruction.seed, Member I planes v)
    (links : ∀ e ∈ obstruction.links, Member I planes e.1 ↔ Member I planes e.2)
    (capacity : obstruction.terminal.premise I planes)
    (host_cover : D 447 = 1469 → D 467 = 0) : D 447 ≠ 1469 := by
  intro h
  exact short467_excludes_sum447 I D C E planes original seed links capacity (host_cover h) h

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native447

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native447.obstruction_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native447.short467_excludes_sum447
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native447.exclude_sum447_of_native_carriers
