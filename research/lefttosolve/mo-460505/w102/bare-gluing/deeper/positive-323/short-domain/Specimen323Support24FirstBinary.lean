import Specimen323ForestSigns

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323.Support24FirstBinary

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def witness : Certificate where
  original := [(3, 1856), (83, 108), (121, 1621), (245, 607), (249, 255), (251, 327), (261, 255), (262, 254), (263, 281), (354, 377), (355, 453), (360, 393), (362, 1095), (363, 392), (731, 972), (747, 742), (749, 1102), (1132, 483), (1215, 999), (1418, 2108)]
  families := [⟨477, 7, 477, 610⟩, ⟨1297, 33, 1297, 1898⟩]
  a := 0
  b := 3
  c := 121
  joins := [⟨0, 3, 3, 1856, 1862⟩,
    ⟨0, 121, 121, 1621, 1617⟩,
    ⟨1862, 1617, 245, 607, 1865⟩,
    ⟨0, 1865, 1297, 33, 1330⟩,
    ⟨121, 1865, 1418, 2108, 485⟩,
    ⟨3, 485, 482, 7, 611⟩,
    ⟨121, 611, 251, 327, 687⟩,
    ⟨1330, 611, 749, 1102, 226⟩,
    ⟨1862, 687, 1132, 483, 1213⟩,
    ⟨485, 1213, 731, 972, 726⟩,
    ⟨0, 726, 363, 392, 674⟩,
    ⟨121, 726, 484, 7, 249⟩,
    ⟨0, 249, 249, 255, 15⟩,
    ⟨611, 249, 362, 1095, 976⟩,
    ⟨1330, 976, 354, 377, 996⟩,
    ⟨674, 996, 1297, 33, 1588⟩,
    ⟨249, 996, 747, 742, 262⟩,
    ⟨121, 1588, 747, 742, 1583⟩,
    ⟨0, 262, 262, 254, 19⟩,
    ⟨226, 262, 360, 393, 178⟩,
    ⟨611, 1583, 1215, 999, 2096⟩,
    ⟨726, 19, 355, 453, 557⟩,
    ⟨674, 178, 263, 281, 692⟩,
    ⟨15, 178, 83, 108, 206⟩,
    ⟨1862, 2096, 261, 255, 1847⟩]

private theorem accepted : accepts witness = true := by decide

/-- In the original signed specimen, D(1297)=33 rules out D(477)=7. -/
theorem excludes_477_of_1297 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (original : ∀ p ∈ originalSigns, D p.1 = p.2) (selected : D 1297 = 33) :
    D 477 ≠ 7 := by
  intro h
  apply excludes_of_accepts I D C E cover cap original witness accepted
  intro f hf
  change f ∈ [⟨477, 7, 477, 610⟩, ⟨1297, 33, 1297, 1898⟩] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with he | he
  · subst f
    exact h
  · subst f
    exact selected

end PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323.Support24FirstBinary

#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323.Support24FirstBinary.excludes_477_of_1297
