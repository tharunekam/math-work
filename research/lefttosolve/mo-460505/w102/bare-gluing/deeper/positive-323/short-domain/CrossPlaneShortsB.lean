import CrossPlaneSignedTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def trial950 : Trial where
  original := []
  hypothesis := (950,0)
  seed := [(87,560), (87,567), (87,748), (107,58), (107,135), (107,1132), (107,1541)]
  links := [((107,924),(107,2053)), ((107,924),(107,2171))]
  steps := [.join 107 ⟨58,1541,950,0,924⟩,
    .transfer (107,924) (107,2053),
    .transfer (107,924) (107,2171)]
  separation := ⟨107,87,937,2053,2171,135,1132,560,567,748,1718,118,1116⟩

theorem trial950_checked : trial950.checked = true := by decide

theorem nonshort950 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial950.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial950.seed, Member I planes v)
    (links : ∀ e ∈ trial950.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 87) 1718)
    (signedExclusion : D 118 ≠ 1116) : D 950 ≠ 0 := by
  have missing : D 118 ≠ 1116 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial950 trial950_checked fixed seed links outside missing

def trial985 : Trial where
  original := []
  hypothesis := (985,0)
  seed := [(447,47), (447,405), (447,1002), (510,0), (510,4), (510,1455), (510,1962)]
  links := []
  steps := [.join 510 ⟨4,1962,985,0,989⟩]
  separation := ⟨510,447,1983,1962,989,1455,0,1002,47,405,1983,985,1454⟩

theorem trial985_checked : trial985.checked = true := by decide

theorem nonshort985 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial985.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial985.seed, Member I planes v)
    (links : ∀ e ∈ trial985.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 447) 1983)
    : D 985 ≠ 0 := by
  intro proposed
  have missing : D 985 ≠ 1454 := by rw [proposed]; decide
  exact CrossPlane.checked_excludes I D C E planes trial985 trial985_checked fixed seed links outside missing proposed

def trial1015 : Trial where
  original := []
  hypothesis := (1015,0)
  seed := [(64,17), (64,314), (104,314), (104,496), (104,514), (367,45), (367,1958)]
  links := [((367,1033),(64,496)), ((367,1033),(64,514))]
  steps := [.join 367 ⟨45,1958,1015,0,1033⟩,
    .transfer (367,1033) (64,496),
    .transfer (367,1033) (64,514)]
  separation := ⟨64,104,0,496,514,314,17,496,514,314,17,45,511⟩

theorem trial1015_checked : trial1015.checked = true := by decide

theorem nonshort1015 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1015.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1015.seed, Member I planes v)
    (links : ∀ e ∈ trial1015.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 104) 17)
    (fixedConflict : D 45 = 281) : D 1015 ≠ 0 := by
  have missing : D 45 ≠ 511 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial1015 trial1015_checked fixed seed links outside missing

def trial1039 : Trial where
  original := []
  hypothesis := (1039,0)
  seed := [(28,59), (28,529), (28,1758), (87,560), (87,567), (87,748)]
  links := [((28,749),(28,760)), ((28,749),(28,878))]
  steps := [.join 28 ⟨529,1758,1039,0,749⟩,
    .transfer (28,749) (28,760),
    .transfer (28,749) (28,878)]
  separation := ⟨28,87,1996,760,878,1758,59,560,567,748,1962,118,1116⟩

theorem trial1039_checked : trial1039.checked = true := by decide

theorem nonshort1039 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1039.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1039.seed, Member I planes v)
    (links : ∀ e ∈ trial1039.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 87) 1962)
    (signedExclusion : D 118 ≠ 1116) : D 1039 ≠ 0 := by
  have missing : D 118 ≠ 1116 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial1039 trial1039_checked fixed seed links outside missing

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.trial950_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.nonshort950
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.trial985_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.nonshort985
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.trial1015_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.nonshort1015
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.trial1039_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsB.nonshort1039
