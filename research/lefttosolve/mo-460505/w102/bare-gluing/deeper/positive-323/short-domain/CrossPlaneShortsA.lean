import CrossPlaneSignedTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def trial275 : Trial where
  original := []
  hypothesis := (275,0)
  seed := [(28,54), (28,173), (28,529), (214,0), (214,28), (214,83), (214,101), (214,355)]
  links := []
  steps := [.join 214 ⟨83,355,275,0,627⟩]
  separation := ⟨214,28,226,28,101,627,0,173,54,529,226,154,672⟩

theorem trial275_checked : trial275.checked = true := by decide

theorem nonshort275 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial275.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial275.seed, Member I planes v)
    (links : ∀ e ∈ trial275.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 28) 226)
    (signedExclusion : D 154 ≠ 672) : D 275 ≠ 0 := by
  have missing : D 154 ≠ 672 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial275 trial275_checked fixed seed links outside missing

def trial781 : Trial where
  original := []
  hypothesis := (781,0)
  seed := [(156,0), (156,243), (156,785), (241,363), (241,824), (241,1565), (681,47), (681,1462)]
  links := [((681,798),(156,1526))]
  steps := [.join 681 ⟨47,1462,781,0,798⟩,
    .transfer (681,798) (156,1526)]
  separation := ⟨156,241,120,785,1526,243,0,824,1565,363,120,741,283⟩

theorem trial781_checked : trial781.checked = true := by decide

theorem nonshort781 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial781.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial781.seed, Member I planes v)
    (links : ∀ e ∈ trial781.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 241) 120)
    (signedExclusion : D 741 ≠ 283) : D 781 ≠ 0 := by
  have missing : D 741 ≠ 283 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial781 trial781_checked fixed seed links outside missing

def trial927 : Trial where
  original := []
  hypothesis := (927,0)
  seed := [(9,0), (9,5), (9,1616), (363,9), (363,1178), (363,1857)]
  links := [((9,932),(9,1428))]
  steps := [.join 9 ⟨5,1616,927,0,932⟩,
    .transfer (9,932) (9,1428)]
  separation := ⟨9,363,1857,0,1616,1428,5,1857,1178,9,1862,934,497⟩

theorem trial927_checked : trial927.checked = true := by decide

theorem nonshort927 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial927.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial927.seed, Member I planes v)
    (links : ∀ e ∈ trial927.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 363) 1862)
    (signedExclusion : D 934 ≠ 497) : D 927 ≠ 0 := by
  have missing : D 934 ≠ 497 := signedExclusion
  exact CrossPlane.checked_excludes I D C E planes trial927 trial927_checked fixed seed links outside missing

def trial948 : Trial where
  original := []
  hypothesis := (948,0)
  seed := [(625,0), (625,366), (625,948), (625,1853), (657,47), (657,1531), (657,1982)]
  links := []
  steps := [.join 625 ⟨0,948,948,0,1572⟩]
  separation := ⟨625,657,662,366,1853,1572,0,47,1531,1982,662,784,1262⟩

theorem trial948_checked : trial948.checked = true := by decide

theorem nonshort948 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ a ∈ trial948.original, D a.1 = a.2)
    (seed : ∀ v ∈ trial948.seed, Member I planes v)
    (links : ∀ e ∈ trial948.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : ¬ I.member (planes 657) 662)
    (fixedConflict : D 784 = 349) : D 948 ≠ 0 := by
  have missing : D 784 ≠ 1262 := by rw [fixedConflict]; decide
  exact CrossPlane.checked_excludes I D C E planes trial948 trial948_checked fixed seed links outside missing

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.trial275_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.nonshort275
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.trial781_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.nonshort781
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.trial927_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.nonshort927
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.trial948_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.CrossPlane.CrossPlaneShortsA.nonshort948
