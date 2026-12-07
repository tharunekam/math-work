import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def sum393_companion97 : Certificate where
  original := [(1416,1842)]
  families := [⟨97,64,97,219⟩, ⟨393,1865,393,1589⟩]
  seed := [(53,363), (53,407), (231,131)]
  links := [((53,278),(231,407)), ((53,278),(231,1003))]
  steps := [.join 53 ⟨363,407,161,64,278⟩,
    .transfer (53,278) (231,407),
    .join 231 ⟨407,131,393,1865,1690⟩,
    .transfer (53,278) (231,1003),
    .join 231 ⟨1003,1690,1416,1842,1699⟩]
  terminal := .exterior (231,1699)

theorem sum393_companion97_checked : sum393_companion97.checked = true := by decide

theorem sum393_companion97_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ sum393_companion97.original, D v.1 = v.2)
    (seed : ∀ v ∈ sum393_companion97.seed, Member I planes v)
    (links : ∀ e ∈ sum393_companion97.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : sum393_companion97.terminal.premise I planes)
    (hypothesis : D 393 = 1865) : D 97 ≠ 64 := by
  intro forbidden
  refine checked_excludes I D C E planes sum393_companion97 sum393_companion97_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨97,64,97,219⟩, ⟨393,1865,393,1589⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact forbidden
  · have last := List.mem_singleton.mp h
    subst o
    exact hypothesis

def short1045_companion901 : Certificate where
  original := []
  families := [⟨901,0,901,1559⟩, ⟨1045,0,1045,1982⟩]
  seed := [(2,0), (2,901)]
  links := [((2,1559),(2,749)), ((2,1559),(2,1764))]
  steps := [.join 2 ⟨0,901,901,0,1559⟩,
    .transfer (2,1559) (2,749),
    .transfer (2,1559) (2,1764),
    .join 2 ⟨749,1764,1045,0,514⟩]
  terminal := .exterior (2,514)

theorem short1045_companion901_checked : short1045_companion901.checked = true := by decide

theorem short1045_companion901_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ short1045_companion901.original, D v.1 = v.2)
    (seed : ∀ v ∈ short1045_companion901.seed, Member I planes v)
    (links : ∀ e ∈ short1045_companion901.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : short1045_companion901.terminal.premise I planes)
    (hypothesis : D 1045 = 0) : D 901 ≠ 0 := by
  intro forbidden
  refine checked_excludes I D C E planes short1045_companion901 short1045_companion901_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨901,0,901,1559⟩, ⟨1045,0,1045,1982⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact forbidden
  · have last := List.mem_singleton.mp h
    subst o
    exact hypothesis

def sum1297_companion1145 : Certificate where
  original := [(337,392)]
  families := [⟨1145,64,1145,2081⟩, ⟨1297,57,1297,1922⟩]
  seed := [(2144,251), (2144,1457), (2144,721)]
  links := [((2144,998),(2144,2177)), ((2144,96),(2144,331)), ((2144,998),(2144,21))]
  steps := [.join 2144 ⟨251,1457,1206,64,1563⟩,
    .join 2144 ⟨1563,721,1354,57,998⟩,
    .transfer (2144,998) (2144,2177),
    .join 2144 ⟨998,2177,1206,64,96⟩,
    .transfer (2144,96) (2144,331),
    .transfer (2144,998) (2144,21),
    .join 2144 ⟨21,331,337,392,76⟩]
  terminal := .exterior (2144,76)

theorem sum1297_companion1145_checked : sum1297_companion1145.checked = true := by decide

theorem sum1297_companion1145_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ v ∈ sum1297_companion1145.original, D v.1 = v.2)
    (seed : ∀ v ∈ sum1297_companion1145.seed, Member I planes v)
    (links : ∀ e ∈ sum1297_companion1145.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : sum1297_companion1145.terminal.premise I planes)
    (hypothesis : D 1297 = 57) : D 1145 ≠ 64 := by
  intro forbidden
  refine checked_excludes I D C E planes sum1297_companion1145 sum1297_companion1145_checked original ?_ seed links terminal
  intro o present
  change o ∈ [⟨1145,64,1145,2081⟩, ⟨1297,57,1297,1922⟩] at present
  rcases List.mem_cons.mp present with h | h
  · subst o
    exact forbidden
  · have last := List.mem_singleton.mp h
    subst o
    exact hypothesis

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.sum393_companion97_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.sum393_companion97_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.short1045_companion901_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.short1045_companion901_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.sum1297_companion1145_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareDonorCompanions.sum1297_companion1145_excluded
