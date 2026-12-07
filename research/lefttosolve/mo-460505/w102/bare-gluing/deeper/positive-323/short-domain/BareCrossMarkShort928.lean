import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMarkShort928

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Original specimen-specific marked incidences, before selecting a native host. -/
def sum431_1762 : Certificate where
  original := [(47,765), (120,607), (244,972), (261,255), (338,472), (354,377), (747,742), (783,999), (893,1055), (931,2098), (932,2049), (1457,1095)]
  families := [⟨928,0,928,1613⟩, ⟨431,1762,431,1604⟩]
  seed := [(4,0), (4,1095), (468,495), (468,2099)]
  links := [((468,170),(307,212)), ((307,212),(307,1467)), ((4,937),(2057,580)), ((4,937),(2057,1468)), ((4,937),(2057,1821)), ((4,937),(2057,1845)), ((4,937),(2057,1902)), ((4,937),(2057,2181)), ((307,724),(2057,171)), ((307,724),(2057,574)), ((2057,324),(2057,371)), ((2057,302),(2057,336)), ((2057,1067),(2057,346)), ((2057,340),(2057,417)), ((2057,355),(2057,1101)), ((2057,1096),(2057,2114)), ((2057,2005),(2057,1681))]
  steps := [.join 4 ⟨0,1095,1095,1762,937⟩,
    .join 468 ⟨495,2099,937,1762,170⟩,
    .transfer (468,170) (307,212),
    .transfer (307,212) (307,1467),
    .transfer (4,937) (2057,580),
    .transfer (4,937) (2057,1468),
    .transfer (4,937) (2057,1821),
    .transfer (4,937) (2057,1845),
    .transfer (4,937) (2057,1902),
    .transfer (4,937) (2057,2181),
    .join 307 ⟨212,1467,932,2049,724⟩,
    .transfer (307,724) (2057,171),
    .transfer (307,724) (2057,574),
    .join 2057 ⟨171,1468,893,1055,1873⟩,
    .join 2057 ⟨574,2181,931,2098,324⟩,
    .transfer (2057,324) (2057,371),
    .join 2057 ⟨371,1873,928,0,1026⟩,
    .join 2057 ⟨580,1026,1457,1095,302⟩,
    .transfer (2057,302) (2057,336),
    .join 2057 ⟨336,580,244,972,1067⟩,
    .transfer (2057,1067) (2057,346),
    .join 2057 ⟨346,580,261,255,340⟩,
    .transfer (2057,340) (2057,417),
    .join 2057 ⟨417,1902,783,999,2118⟩,
    .join 2057 ⟨1845,2118,354,377,1841⟩,
    .join 2057 ⟨1821,1841,47,765,355⟩,
    .transfer (2057,355) (2057,1101),
    .join 2057 ⟨1101,1821,747,742,1096⟩,
    .transfer (2057,1096) (2057,2114),
    .join 2057 ⟨1468,2114,338,472,2005⟩,
    .transfer (2057,2005) (2057,1681),
    .join 2057 ⟨1468,1681,120,607,2168⟩]
  terminal := .exterior (2057,2168)

theorem sum431_1762_checked : sum431_1762.checked = true := by decide

theorem sum431_1762_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ sum431_1762.original, D p.1 = p.2)
    (seed : ∀ p ∈ sum431_1762.seed, Member I planes p)
    (links : ∀ e ∈ sum431_1762.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : sum431_1762.terminal.premise I planes)
    (short928 : D 928 = 0) : D 431 ≠ 1762 := by
  intro bad
  refine checked_excludes I D C E planes sum431_1762 sum431_1762_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨928,0,928,1613⟩, ⟨431,1762,431,1604⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact short928
  · have last := List.mem_singleton.mp h
    subst o
    exact bad

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMarkShort928

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMarkShort928.sum431_1762_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMarkShort928.sum431_1762_excluded
