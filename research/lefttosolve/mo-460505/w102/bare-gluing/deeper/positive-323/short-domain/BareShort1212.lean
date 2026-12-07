import ForestSignedClause

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest.Bare1212

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Closing the triangle 0, 4, 809 under the original signed lines and short 1212. -/
def trace : Certificate where
  original := [(4,734), (809,650), (1418,2108), (731,972), (81,810), (89,112), (892,483), (27,32), (1417,1856), (737,742), (1421,1936), (783,999), (784,349), (1444,2049), (1,0), (808,1621), (1133,349), (1416,1842), (29,392), (82,92), (243,254), (35,112), (87,1936), (88,327)]
  families := [⟨1212,0,1212,2064⟩]
  a := 0
  b := 4
  c := 809
  joins := [⟨0,4,4,734,730⟩,
    ⟨0,809,809,650,2145⟩,
    ⟨730,2145,1418,2108,1537⟩,
    ⟨809,1537,731,972,1050⟩,
    ⟨1050,2145,1212,0,81⟩,
    ⟨0,81,81,810,729⟩,
    ⟨4,81,89,112,27⟩,
    ⟨81,730,892,483,1862⟩,
    ⟨0,27,27,32,5⟩,
    ⟨0,1862,1417,1856,3⟩,
    ⟨4,729,737,742,9⟩,
    ⟨4,1862,1421,1936,82⟩,
    ⟨27,729,783,999,243⟩,
    ⟨27,730,784,349,1860⟩,
    ⟨27,1862,1444,2049,244⟩,
    ⟨729,730,1,0,731⟩,
    ⟨729,1537,808,1621,1659⟩,
    ⟨729,1862,1133,349,29⟩,
    ⟨729,2145,1416,1842,2154⟩,
    ⟨0,29,29,392,363⟩,
    ⟨0,82,82,92,10⟩,
    ⟨0,243,243,254,11⟩,
    ⟨3,29,35,112,83⟩,
    ⟨3,81,87,1936,1861⟩,
    ⟨3,82,88,327,245⟩]

theorem trace_checked : trace.checked = true := by decide

theorem short1212_impossible {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (points : List (Fin 2187)), points.Nodup →
      (∀ x ∈ points, I.member P x) → points.length ≤ 27)
    (original : ∀ v ∈ trace.original, D v.1 = v.2) : D 1212 ≠ 0 := by
  intro candidate
  refine checked_excludes I D C E cover cap trace trace_checked original ?_
  intro orbit membership
  have h : orbit = ⟨1212,0,1212,2064⟩ := List.mem_singleton.mp membership
  subst orbit
  exact candidate

end PlaneTranslateCertificate.SignedJoinTrace.Forest.Bare1212

#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Bare1212.trace_checked
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Bare1212.short1212_impossible
