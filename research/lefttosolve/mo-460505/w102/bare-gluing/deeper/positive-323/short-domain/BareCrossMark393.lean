import IncidenceClassTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Original specimen-specific marked incidences, before selecting a native host. -/
def sum453_1228 : Certificate where
  original := [(100,1925), (101,453), (355,453)]
  families := [⟨393,1865,393,1589⟩, ⟨453,1228,453,1126⟩]
  seed := [(577,0), (577,2144), (2448,11), (2448,933)]
  links := [((2448,647),(587,405)), ((587,405),(587,615)), ((577,1598),(587,747)), ((587,405),(587,893)), ((577,1598),(587,2136)), ((587,1784),(587,1519)), ((587,1994),(587,2065))]
  steps := [.join 577 ⟨0,2144,1126,1228,1598⟩,
    .join 2448 ⟨11,933,925,1228,647⟩,
    .transfer (2448,647) (587,405),
    .transfer (587,405) (587,615),
    .transfer (577,1598) (587,747),
    .transfer (587,405) (587,893),
    .transfer (577,1598) (587,2136),
    .join 587 ⟨747,893,100,1925,312⟩,
    .join 587 ⟨312,615,393,1865,1784⟩,
    .transfer (587,1784) (587,1519),
    .join 587 ⟨1519,2136,355,453,1994⟩,
    .transfer (587,1994) (587,2065),
    .join 587 ⟨2065,2136,101,453,1691⟩,
    .join 587 ⟨405,1691,1021,1865,129⟩]
  terminal := .exterior (587,129)

theorem sum453_1228_checked : sum453_1228.checked = true := by decide

theorem sum453_1228_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ sum453_1228.original, D p.1 = p.2)
    (seed : ∀ p ∈ sum453_1228.seed, Member I planes p)
    (links : ∀ e ∈ sum453_1228.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : sum453_1228.terminal.premise I planes)
    (sum393 : D 393 = 1865) : D 453 ≠ 1228 := by
  intro bad
  refine checked_excludes I D C E planes sum453_1228 sum453_1228_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨393,1865,393,1589⟩, ⟨453,1228,453,1126⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact sum393
  · have last := List.mem_singleton.mp h
    subst o
    exact bad

/-- Original specimen-specific marked incidences, before selecting a native host. -/
def sum105_916 : Certificate where
  original := [(930,1621)]
  families := [⟨393,1865,393,1589⟩, ⟨105,916,105,811⟩]
  seed := [(272,83), (272,891), (3054,297)]
  links := [((272,188),(272,510)), ((272,188),(272,647)), ((272,188),(3054,1781)), ((3054,1919),(272,1404)), ((272,1282),(272,1245))]
  steps := [.join 272 ⟨83,891,811,916,188⟩,
    .transfer (272,188) (272,510),
    .transfer (272,188) (272,647),
    .transfer (272,188) (3054,1781),
    .join 3054 ⟨297,1781,742,916,1919⟩,
    .transfer (3054,1919) (272,1404),
    .join 272 ⟨510,1404,930,1621,1282⟩,
    .transfer (272,1282) (272,1245),
    .join 272 ⟨647,1245,961,1865,819⟩]
  terminal := .exterior (272,819)

theorem sum105_916_checked : sum105_916.checked = true := by decide

theorem sum105_916_excluded {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane)
    (fixed : ∀ p ∈ sum105_916.original, D p.1 = p.2)
    (seed : ∀ p ∈ sum105_916.seed, Member I planes p)
    (links : ∀ e ∈ sum105_916.links, Member I planes e.1 ↔ Member I planes e.2)
    (outside : sum105_916.terminal.premise I planes)
    (sum393 : D 393 = 1865) : D 105 ≠ 916 := by
  intro bad
  refine checked_excludes I D C E planes sum105_916 sum105_916_checked fixed ?_ seed links outside
  intro o ho
  change o ∈ [⟨393,1865,393,1589⟩, ⟨105,916,105,811⟩] at ho
  rcases List.mem_cons.mp ho with h | h
  · subst o
    exact sum393
  · have last := List.mem_singleton.mp h
    subst o
    exact bad

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393.sum453_1228_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393.sum453_1228_excluded
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393.sum105_916_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.BareCrossMark393.sum105_916_excluded
