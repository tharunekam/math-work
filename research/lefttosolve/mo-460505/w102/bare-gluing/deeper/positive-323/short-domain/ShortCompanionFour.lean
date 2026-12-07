import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def short904Sum13 : Certificate where
  original := []
  families := [⟨13,128,13,124⟩, ⟨904,0,904,1565⟩]
  seed := [(11,27), (11,138)]
  links := [((11,53),(11,1579))]
  steps := [.join 11 ⟨27,138,111,128,53⟩,
    .transfer (11,53) (11,1579),
    .join 11 ⟨53,1579,904,0,918⟩]
  terminal := .exterior (11,918)

theorem short904Sum13_checked : short904Sum13.checked = true := by decide

theorem short904Sum13_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ p ∈ short904Sum13.original, D p.1 = p.2)
    (seed : ∀ p ∈ short904Sum13.seed, Member I planes p)
    (links : ∀ e ∈ short904Sum13.links, Member I planes e.1 ↔ Member I planes e.2)
    (exterior : short904Sum13.terminal.premise I planes)
    (hshort : D 904 = 0) : D 13 ≠ 128 := by
  intro hlong
  refine checked_excludes I D C E planes short904Sum13 short904Sum13_checked original ?_ seed links exterior
  intro o ho
  change o ∈ [⟨13,128,13,124⟩, ⟨904,0,904,1565⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact hlong
  · have last := List.mem_singleton.mp h
    subst o
    exact hshort

def short928Sum441 : Certificate where
  original := []
  families := [⟨441,1302,441,1212⟩, ⟨928,0,928,1613⟩]
  seed := [(97,4), (97,1050), (97,1537), (97,2145)]
  links := []
  steps := [.join 97 ⟨4,1537,771,1302,2068⟩,
    .join 97 ⟨1050,2145,1212,1302,1383⟩,
    .join 97 ⟨2068,1383,928,0,566⟩]
  terminal := .exterior (97,566)

theorem short928Sum441_checked : short928Sum441.checked = true := by decide

theorem short928Sum441_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ p ∈ short928Sum441.original, D p.1 = p.2)
    (seed : ∀ p ∈ short928Sum441.seed, Member I planes p)
    (links : ∀ e ∈ short928Sum441.links, Member I planes e.1 ↔ Member I planes e.2)
    (exterior : short928Sum441.terminal.premise I planes)
    (hshort : D 928 = 0) : D 441 ≠ 1302 := by
  intro hlong
  refine checked_excludes I D C E planes short928Sum441 short928Sum441_checked original ?_ seed links exterior
  intro o ho
  change o ∈ [⟨441,1302,441,1212⟩, ⟨928,0,928,1613⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact hlong
  · have last := List.mem_singleton.mp h
    subst o
    exact hshort

def short997Sum115 : Certificate where
  original := []
  families := [⟨115,348,115,317⟩, ⟨997,0,997,1958⟩]
  seed := [(498,361), (498,545)]
  links := [((498,255),(498,1216))]
  steps := [.join 498 ⟨361,545,454,348,255⟩,
    .transfer (498,255) (498,1216),
    .join 498 ⟨255,1216,997,0,1484⟩]
  terminal := .exterior (498,1484)

theorem short997Sum115_checked : short997Sum115.checked = true := by decide

theorem short997Sum115_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ p ∈ short997Sum115.original, D p.1 = p.2)
    (seed : ∀ p ∈ short997Sum115.seed, Member I planes p)
    (links : ∀ e ∈ short997Sum115.links, Member I planes e.1 ↔ Member I planes e.2)
    (exterior : short997Sum115.terminal.premise I planes)
    (hshort : D 997 = 0) : D 115 ≠ 348 := by
  intro hlong
  refine checked_excludes I D C E planes short997Sum115 short997Sum115_checked original ?_ seed links exterior
  intro o ho
  change o ∈ [⟨115,348,115,317⟩, ⟨997,0,997,1958⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact hlong
  · have last := List.mem_singleton.mp h
    subst o
    exact hshort

def short1045Sum119 : Certificate where
  original := []
  families := [⟨119,1051,119,1178⟩, ⟨1045,0,1045,1982⟩]
  seed := [(1,490), (1,1862)]
  links := [((1,1870),(1,933))]
  steps := [.join 1 ⟨490,1862,1178,1051,1870⟩,
    .transfer (1,1870) (1,933),
    .join 1 ⟨1870,933,1045,0,728⟩]
  terminal := .exterior (1,728)

theorem short1045Sum119_checked : short1045Sum119.checked = true := by decide

theorem short1045Sum119_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ p ∈ short1045Sum119.original, D p.1 = p.2)
    (seed : ∀ p ∈ short1045Sum119.seed, Member I planes p)
    (links : ∀ e ∈ short1045Sum119.links, Member I planes e.1 ↔ Member I planes e.2)
    (exterior : short1045Sum119.terminal.premise I planes)
    (hshort : D 1045 = 0) : D 119 ≠ 1051 := by
  intro hlong
  refine checked_excludes I D C E planes short1045Sum119 short1045Sum119_checked original ?_ seed links exterior
  intro o ho
  change o ∈ [⟨119,1051,119,1178⟩, ⟨1045,0,1045,1982⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact hlong
  · have last := List.mem_singleton.mp h
    subst o
    exact hshort

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short904Sum13_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short904Sum13_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short928Sum441_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short928Sum441_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short997Sum115_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short997Sum115_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short1045Sum119_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.ShortCompanionFour.short1045Sum119_excluded
