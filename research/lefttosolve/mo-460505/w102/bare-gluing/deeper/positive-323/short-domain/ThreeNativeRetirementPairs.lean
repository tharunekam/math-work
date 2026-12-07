import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Original-coordinate incidence evidence for the short directions 416 and 911. -/
def short416_and_short911 : Certificate where
  original := [(747,742)]
  families := [⟨416,0,416,586⟩, ⟨911,0,911,1549⟩]
  seed := [(2,416), (2,0), (2,11), (2,892)]
  links := [((2,1557),(2,2009)), ((2,586),(2,542))]
  steps := [.join 2 ⟨416,0,416,0,586⟩,
    .join 2 ⟨11,892,911,0,1557⟩,
    .transfer (2,1557) (2,2009),
    .transfer (2,586) (2,542),
    .join 2 ⟨2009,542,747,742,2001⟩]
  terminal := .exterior (2,2001)

theorem short416_and_short911_checked : short416_and_short911.checked = true := by decide

theorem short416_and_short911_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ short416_and_short911.original, D v.1 = v.2)
    (seed : ∀ v ∈ short416_and_short911.seed, Member I planes v)
    (links : ∀ e ∈ short416_and_short911.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : short416_and_short911.terminal.premise I planes) :
    ¬ (D 416 = 0 ∧ D 911 = 0) := by
  rintro ⟨first, second⟩
  refine checked_excludes I D C E planes short416_and_short911 short416_and_short911_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨416,0,416,586⟩, ⟨911,0,911,1549⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact first
  · have last := List.mem_singleton.mp h
    subst o
    exact second

/-- Original-coordinate incidence evidence for the short directions 964 and 1096. -/
def short964_and_short1096 : Certificate where
  original := [(1254,1925), (1133,349)]
  families := [⟨964,0,964,1577⟩, ⟨1096,0,1096,2183⟩]
  seed := [(536,1700), (536,123), (440,0), (71,719), (71,750)]
  links := [((71,1810),(440,2183)), ((536,736),(440,1612)), ((440,1096),(440,377))]
  steps := [.join 536 ⟨1700,123,964,0,736⟩,
    .join 71 ⟨719,750,1096,0,1810⟩,
    .transfer (71,1810) (440,2183),
    .join 440 ⟨0,2183,1096,0,1096⟩,
    .transfer (536,736) (440,1612),
    .join 440 ⟨1096,1612,1254,1925,1512⟩,
    .transfer (440,1096) (440,377),
    .join 440 ⟨377,1512,1133,349,731⟩]
  terminal := .exterior (440,731)

theorem short964_and_short1096_checked : short964_and_short1096.checked = true := by decide

theorem short964_and_short1096_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ short964_and_short1096.original, D v.1 = v.2)
    (seed : ∀ v ∈ short964_and_short1096.seed, Member I planes v)
    (links : ∀ e ∈ short964_and_short1096.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : short964_and_short1096.terminal.premise I planes) :
    ¬ (D 964 = 0 ∧ D 1096 = 0) := by
  rintro ⟨first, second⟩
  refine checked_excludes I D C E planes short964_and_short1096 short964_and_short1096_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨964,0,964,1577⟩, ⟨1096,0,1096,2183⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact first
  · have last := List.mem_singleton.mp h
    subst o
    exact second

/-- Original-coordinate incidence evidence for the short directions 84 and 440. -/
def short84_and_short440 : Certificate where
  original := []
  families := [⟨84,0,84,168⟩, ⟨440,0,440,625⟩]
  seed := [(202,84), (202,0), (1141,0), (44,89)]
  links := [((202,168),(1141,440)), ((1141,625),(44,702))]
  steps := [.join 202 ⟨84,0,84,0,168⟩,
    .transfer (202,168) (1141,440),
    .join 1141 ⟨0,440,440,0,625⟩,
    .transfer (1141,625) (44,702),
    .join 44 ⟨89,702,440,0,274⟩]
  terminal := .exterior (44,274)

theorem short84_and_short440_checked : short84_and_short440.checked = true := by decide

theorem short84_and_short440_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ short84_and_short440.original, D v.1 = v.2)
    (seed : ∀ v ∈ short84_and_short440.seed, Member I planes v)
    (links : ∀ e ∈ short84_and_short440.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : short84_and_short440.terminal.premise I planes) :
    ¬ (D 84 = 0 ∧ D 440 = 0) := by
  rintro ⟨first, second⟩
  refine checked_excludes I D C E planes short84_and_short440 short84_and_short440_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨84,0,84,168⟩, ⟨440,0,440,625⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact first
  · have last := List.mem_singleton.mp h
    subst o
    exact second

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short416_and_short911_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short416_and_short911_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short964_and_short1096_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short964_and_short1096_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short84_and_short440_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.NativeRetirementPairs.short84_and_short440_excluded
