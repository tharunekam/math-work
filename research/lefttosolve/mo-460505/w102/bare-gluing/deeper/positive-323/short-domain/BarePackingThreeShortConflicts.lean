import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def pair133_883 : Certificate where
  original := []
  families := [⟨133,0,133,230⟩, ⟨883,0,883,1658⟩]
  seed := [(221,0), (221,133), (3365,250)]
  links := [((221,230),(3365,1905))]
  steps := [.join 221 ⟨0,133,133,0,230⟩,
    .transfer (221,230) (3365,1905),
    .join 3365 ⟨1905,250,883,0,1133⟩]
  terminal := .exterior (3365,1133)

theorem pair133_883_checked : pair133_883.checked = true := by decide

theorem pair133_883_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ pair133_883.original, D p.1 = p.2)
    (seed : ∀ p ∈ pair133_883.seed, Member I planes p)
    (links : ∀ e ∈ pair133_883.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : pair133_883.terminal.premise I planes)
    (firstShort : D 133 = 0) : D 883 ≠ 0 := by
  intro otherShort
  refine checked_excludes I D C E planes pair133_883 pair133_883_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨133,0,133,230⟩, ⟨883,0,883,1658⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact firstShort
  · have last := List.mem_singleton.mp h
    subst o
    exact otherShort

def pair133_913 : Certificate where
  original := []
  families := [⟨133,0,133,230⟩, ⟨913,0,913,1556⟩]
  seed := [(285,0), (285,46), (285,165)]
  links := [((285,152),(285,1556))]
  steps := [.join 285 ⟨46,165,133,0,152⟩,
    .transfer (285,152) (285,1556),
    .join 285 ⟨1556,0,913,0,913⟩]
  terminal := .exterior (285,913)

theorem pair133_913_checked : pair133_913.checked = true := by decide

theorem pair133_913_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ pair133_913.original, D p.1 = p.2)
    (seed : ∀ p ∈ pair133_913.seed, Member I planes p)
    (links : ∀ e ∈ pair133_913.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : pair133_913.terminal.premise I planes)
    (firstShort : D 133 = 0) : D 913 ≠ 0 := by
  intro otherShort
  refine checked_excludes I D C E planes pair133_913 pair133_913_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨133,0,133,230⟩, ⟨913,0,913,1556⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact firstShort
  · have last := List.mem_singleton.mp h
    subst o
    exact otherShort

def pair803_1428 : Certificate where
  original := []
  families := [⟨803,0,803,1495⟩, ⟨1428,0,1428,1848⟩]
  seed := [(423,367), (423,1862)]
  links := [((423,1059),(423,1406))]
  steps := [.join 423 ⟨367,1862,803,0,1059⟩,
    .transfer (423,1059) (423,1406),
    .join 423 ⟨1406,1862,1428,0,14⟩]
  terminal := .exterior (423,14)

theorem pair803_1428_checked : pair803_1428.checked = true := by decide

theorem pair803_1428_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ pair803_1428.original, D p.1 = p.2)
    (seed : ∀ p ∈ pair803_1428.seed, Member I planes p)
    (links : ∀ e ∈ pair803_1428.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : pair803_1428.terminal.premise I planes)
    (firstShort : D 803 = 0) : D 1428 ≠ 0 := by
  intro otherShort
  refine checked_excludes I D C E planes pair803_1428 pair803_1428_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨803,0,803,1495⟩, ⟨1428,0,1428,1848⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact firstShort
  · have last := List.mem_singleton.mp h
    subst o
    exact otherShort

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair133_883_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair133_883_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair133_913_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair133_913_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair803_1428_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BarePackingThreeShortConflicts.pair803_1428_excluded
