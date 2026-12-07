import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native1352CrossMark

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Physical flags and class links hold under original native table 7#1352. -/
def certificate : Certificate where
  original := [(904,0), (1131,650), (1457,1095)]
  families := [⟨32,1880,32,1929⟩]
  seed := [(610,920), (837,28), (837,57)]
  links := [((837,1876),(610,338)), ((610,338),(837,93)), ((610,338),(837,676)), ((610,338),(837,1064)), ((610,949),(837,1622)), ((837,1524),(837,1519)), ((837,783),(0,6))]
  steps := [.join 837 ⟨28,57,32,1880,1876⟩,
    .transfer (837,1876) (610,338),
    .transfer (610,338) (837,93),
    .transfer (610,338) (837,676),
    .transfer (610,338) (837,1064),
    .join 610 ⟨338,920,1347,1880,949⟩,
    .transfer (610,949) (837,1622),
    .join 837 ⟨93,1622,904,0,754⟩,
    .join 837 ⟨676,754,1131,650,1524⟩,
    .transfer (837,1524) (837,1519),
    .join 837 ⟨1064,1519,1457,1095,783⟩,
    .transfer (837,783) (0,6)]
  terminal := .exterior (0,6)

theorem certificate_checked : certificate.checked = true := by decide

theorem sum32_ne_1880 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ certificate.original, D p.1 = p.2)
    (seed : ∀ p ∈ certificate.seed, Member I planes p)
    (links : ∀ e ∈ certificate.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : certificate.terminal.premise I planes) : D 32 ≠ 1880 := by
  intro bad
  refine checked_excludes I D C E planes certificate certificate_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨32,1880,32,1929⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact bad

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native1352CrossMark

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native1352CrossMark.certificate_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Native1352CrossMark.sum32_ne_1880
