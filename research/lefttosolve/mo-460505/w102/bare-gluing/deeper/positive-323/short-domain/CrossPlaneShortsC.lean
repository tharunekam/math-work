import CrossPlaneSignedTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def trial1082 : Trial where
  original := []
  hypothesis := (1082,0)
  seed := [(12,10), (12,63), (12,2137), (15,0), (15,9), (15,65), (15,2161)]
  links := [((15,1082),(15,2136))]
  steps := [.join 15 ⟨0,2161,1082,0,1082⟩,
    .transfer (15,1082) (15,2136)]
  separation := ⟨15,12,1,9,65,2136,0,10,63,2137,1,28,2129⟩

theorem trial1082_checked : trial1082.checked = true := by decide

theorem nonshort1082 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1082.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1082.seed, Member I planes v)
    (links : ∀ e ∈ trial1082.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 12) 1)
    (fixedConflict : D 28 = 108) : D 1082 ≠ 0 := by
  have missing : D 28 ≠ 2129 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial1082 trial1082_checked fixed seed links outside missing

def trial1175 : Trial where
  original := []
  hypothesis := (1175,0)
  seed := [(28,54), (28,59), (28,2019), (362,0), (362,1857), (362,1862), (470,494), (470,928)]
  links := [((470,1857),(362,879))]
  steps := [.join 470 ⟨494,928,1175,0,1857⟩,
    .transfer (470,1857) (362,879)]
  separation := ⟨362,28,1392,1857,1862,879,0,54,59,2019,1392,5,1970⟩

theorem trial1175_checked : trial1175.checked = true := by decide

theorem nonshort1175 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1175.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1175.seed, Member I planes v)
    (links : ∀ e ∈ trial1175.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 28) 1392)
    (fixedConflict : D 5 = 32) : D 1175 ≠ 0 := by
  have missing : D 5 ≠ 1970 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial1175 trial1175_checked fixed seed links outside missing

def trial1211 : Trial where
  original := []
  hypothesis := (1211,0)
  seed := [(98,0), (98,137), (98,2121), (98,2145), (99,0), (99,827), (99,2092)]
  links := [((98,1021),(98,961))]
  steps := [.join 98 ⟨137,2121,1211,0,1021⟩,
    .transfer (98,1021) (98,961)]
  separation := ⟨98,99,190,137,961,2145,0,0,827,2092,190,827,720⟩

theorem trial1211_checked : trial1211.checked = true := by decide

theorem nonshort1211 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1211.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1211.seed, Member I planes v)
    (links : ∀ e ∈ trial1211.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 99) 190)
    (signedExclusion : D 827 ≠ 720) : D 1211 ≠ 0 := by
  have missing : D 827 ≠ 720 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial1211 trial1211_checked fixed seed links outside missing

def trial1301 : Trial where
  original := []
  hypothesis := (1301,0)
  seed := [(537,364), (537,1174), (537,1354), (572,0), (572,1025), (572,1585), (572,1835)]
  links := [((572,696),(572,2015))]
  steps := [.join 572 ⟨1025,1585,1301,0,696⟩,
    .transfer (572,696) (572,2015)]
  separation := ⟨572,537,1565,1835,2015,1025,0,1174,1354,364,1565,450,1827⟩

theorem trial1301_checked : trial1301.checked = true := by decide

theorem nonshort1301 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1301.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1301.seed, Member I planes v)
    (links : ∀ e ∈ trial1301.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 537) 1565)
    (signedExclusion : D 450 ≠ 1827) : D 1301 ≠ 0 := by
  have missing : D 450 ≠ 1827 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial1301 trial1301_checked fixed seed links outside missing

def trial1381 : Trial where
  original := []
  hypothesis := (1381,0)
  seed := [(68,0), (68,45), (68,263), (68,1835), (2233,0), (2233,1997), (2233,2073)]
  links := [((68,1426),(68,348)), ((68,1426),(68,1272))]
  steps := [.join 68 ⟨45,1835,1381,0,1426⟩,
    .transfer (68,1426) (68,348),
    .transfer (68,1426) (68,1272)]
  separation := ⟨68,2233,1734,263,348,1272,0,1997,2073,0,1734,88,1118⟩

theorem trial1381_checked : trial1381.checked = true := by decide

theorem nonshort1381 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial1381.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial1381.seed, Member I planes v)
    (links : ∀ e ∈ trial1381.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 2233) 1734)
    (fixedConflict : D 88 = 327) : D 1381 ≠ 0 := by
  have missing : D 88 ≠ 1118 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial1381 trial1381_checked fixed seed links outside missing

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.trial1082_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.nonshort1082
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.trial1175_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.nonshort1175
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.trial1211_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.nonshort1211
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.trial1301_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.nonshort1301
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.trial1381_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsC.nonshort1381
