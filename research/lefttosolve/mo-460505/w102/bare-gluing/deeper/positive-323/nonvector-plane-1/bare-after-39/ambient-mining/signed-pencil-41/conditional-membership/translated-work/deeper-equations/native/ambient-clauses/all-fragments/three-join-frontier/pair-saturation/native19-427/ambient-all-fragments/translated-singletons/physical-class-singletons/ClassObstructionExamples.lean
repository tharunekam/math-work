import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def bareExterior : Certificate where
  original := [(17,742), (121,1621)]
  families := [⟨49,926,49,904⟩]
  seed := [(8,16), (8,29), (362,250), (362,1803)]
  links := [((8,911),(3224,1791)), ((8,911),(3224,1798)), ((362,1825),(3224,1803)), ((3224,336),(3224,1763))]
  steps := [.join 8 ⟨16,29,49,926,911⟩,
    .transfer (8,911) (3224,1791),
    .transfer (8,911) (3224,1798),
    .join 362 ⟨250,1803,904,926,1825⟩,
    .transfer (362,1825) (3224,1803),
    .join 3224 ⟨1798,1803,17,742,336⟩,
    .transfer (3224,336) (3224,1763),
    .join 3224 ⟨1791,1763,121,1621,1103⟩]
  terminal := .exterior (3224,1103)

theorem bareExterior_checked : bareExterior.checked = true := by decide

theorem bareExterior_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ a ∈ bareExterior.original, D a.1 = a.2)
    (seed : ∀ v ∈ bareExterior.seed, Member I planes v)
    (links : ∀ e ∈ bareExterior.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : bareExterior.terminal.premise I planes) : D 49 ≠ 926 := by
  intro proposed
  refine checked_excludes I D C E planes bareExterior bareExterior_checked original ?_ seed links terminal
  intro o present
  have pick : o = ⟨49,926,49,904⟩ := List.mem_singleton.mp present
  cases pick
  exact proposed

def bareCapacity : Certificate where
  original := [(28,108), (1254,1925), (1131,650), (89,112), (1445,1788), (100,1925), (27,32), (121,1621), (1456,650), (137,472)]
  families := [⟨49,948,49,929⟩]
  seed := [(488,0), (488,46), (488,152), (488,558), (488,1556), (488,1853), (146,0), (146,49), (219,383), (219,1933), (146,3)]
  links := [((146,929),(219,62)), ((146,929),(219,1939)), ((219,232),(488,300)), ((219,232),(488,191)), ((219,232),(488,163)), ((146,929),(146,216)), ((146,929),(146,910)), ((146,65),(146,1914)), ((146,146),(488,2093)), ((146,146),(488,1859)), ((146,146),(488,6)), ((488,1911),(488,222)), ((488,71),(488,800)), ((488,71),(488,125)), ((488,71),(488,118)), ((488,71),(488,36))]
  steps := [.join 146 ⟨0,49,49,948,929⟩,
    .transfer (146,929) (219,62),
    .transfer (146,929) (219,1939),
    .join 219 ⟨383,1933,916,948,1911⟩,
    .join 219 ⟨1939,1911,28,108,1751⟩,
    .join 219 ⟨62,1751,1254,1925,232⟩,
    .transfer (219,232) (488,300),
    .transfer (219,232) (488,191),
    .transfer (219,232) (488,163),
    .transfer (146,929) (146,216),
    .transfer (146,929) (146,910),
    .join 146 ⟨910,3,916,948,65⟩,
    .transfer (146,65) (146,1914),
    .join 146 ⟨216,1914,1254,1925,146⟩,
    .transfer (146,146) (488,2093),
    .transfer (146,146) (488,1859),
    .transfer (146,146) (488,6),
    .join 488 ⟨300,1853,916,948,1831⟩,
    .join 488 ⟨191,2093,1131,650,916⟩,
    .join 488 ⟨163,6,89,112,195⟩,
    .join 488 ⟨1859,1831,28,108,1911⟩,
    .transfer (488,1911) (488,222),
    .join 488 ⟨6,46,49,948,935⟩,
    .join 488 ⟨6,1831,1445,1788,71⟩,
    .transfer (488,71) (488,800),
    .transfer (488,71) (488,125),
    .transfer (488,71) (488,118),
    .transfer (488,71) (488,36),
    .join 488 ⟨195,125,100,1925,1884⟩,
    .join 488 ⟨1911,1884,27,32,1889⟩,
    .join 488 ⟨118,6,121,1621,1614⟩,
    .join 488 ⟨36,1859,1456,650,1059⟩,
    .join 488 ⟨1884,1831,137,472,2139⟩]
  terminal := .capacity 488 [0,46,152,558,1556,1853,300,191,163,2093,1859,6,1831,916,195,1911,222,935,71,800,125,118,36,1884,1889,1614,1059,2139]

theorem bareCapacity_checked : bareCapacity.checked = true := by decide

theorem bareCapacity_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ a ∈ bareCapacity.original, D a.1 = a.2)
    (seed : ∀ v ∈ bareCapacity.seed, Member I planes v)
    (links : ∀ e ∈ bareCapacity.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : bareCapacity.terminal.premise I planes) : D 49 ≠ 948 := by
  intro proposed
  refine checked_excludes I D C E planes bareCapacity bareCapacity_checked original ?_ seed links terminal
  intro o present
  have pick : o = ⟨49,948,49,929⟩ := List.mem_singleton.mp present
  cases pick
  exact proposed

def conditionalExterior : Certificate where
  original := [(112,1637)]
  families := [⟨31,692,31,661⟩]
  seed := [(33,49), (33,652)]
  links := [((33,18),(33,242))]
  steps := [.join 33 ⟨49,652,369,692,18⟩,
    .transfer (33,18) (33,242),
    .join 33 ⟨18,242,112,1637,1485⟩]
  terminal := .exterior (33,1485)

theorem conditionalExterior_checked : conditionalExterior.checked = true := by decide

theorem conditionalExterior_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (original : ∀ a ∈ conditionalExterior.original, D a.1 = a.2)
    (seed : ∀ v ∈ conditionalExterior.seed, Member I planes v)
    (links : ∀ e ∈ conditionalExterior.links, Member I planes e.1 ↔ Member I planes e.2)
    (terminal : conditionalExterior.terminal.premise I planes) : D 31 ≠ 692 := by
  intro proposed
  refine checked_excludes I D C E planes conditionalExterior conditionalExterior_checked original ?_ seed links terminal
  intro o present
  have pick : o = ⟨31,692,31,661⟩ := List.mem_singleton.mp present
  cases pick
  exact proposed

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.bareExterior_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.bareExterior_excludes
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.bareCapacity_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.bareCapacity_excludes
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.conditionalExterior_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.Examples.conditionalExterior_excludes
