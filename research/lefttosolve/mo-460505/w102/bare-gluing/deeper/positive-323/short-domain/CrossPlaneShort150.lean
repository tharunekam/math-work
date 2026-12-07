import CrossPlaneSignedTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShort150

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def trial150 : Trial where
  original := []
  hypothesis := (150,0)
  seed := [(28,737), (28,1596), (28,1758), (305,0), (305,150), (305,1690), (305,1852)]
  links := [((305,210),(305,819))]
  steps := [.join 305 ⟨0,150,150,0,210⟩,
    .transfer (305,210) (305,819)]
  separation := ⟨305,28,188,1690,1852,819,0,1596,1758,737,188,405,1814⟩

theorem trial150_checked : trial150.checked = true := by decide

theorem nonshort150 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial150.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial150.seed, Member I planes v)
    (links : ∀ e ∈ trial150.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 28) 188)
    (fixedConflict : D 405 = 1055) : D 150 ≠ 0 := by
  have missing : D 405 ≠ 1814 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial150 trial150_checked fixed seed links outside missing

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShort150

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShort150.trial150_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShort150.nonshort150
