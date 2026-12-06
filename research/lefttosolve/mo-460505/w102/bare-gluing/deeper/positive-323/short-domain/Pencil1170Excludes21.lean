import SignedJoinTrace

namespace PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def pencilSigns : List (Nat × Nat) :=
  [(41, 1170), (15, 255), (1443, 349), (9, 1842), (1256, 1936), (99, 92), (1211, 1170), (135, 112), (45, 281), (261, 255), (1255, 483), (34, 32), (88, 327), (356, 1102), (1141, 1170)]

private def pencilSeed : List (Fin 2187) :=
  [0, 11, 243, 322, 416, 892, 901, 1781, 2022, 21]

private def pencilSteps : List Step :=
  [⟨322, 243, 41, 1170, 1454⟩,
   ⟨21, 0, 15, 255, 261⟩,
   ⟨1454, 11, 1443, 349, 2154⟩,
   ⟨261, 243, 9, 1842, 2094⟩,
   ⟨2154, 901, 1256, 1936, 2076⟩,
   ⟨2094, 2022, 99, 92, 2015⟩,
   ⟨2076, 11, 1211, 1170, 2038⟩,
   ⟨2076, 243, 1443, 349, 1027⟩,
   ⟨2076, 2022, 135, 112, 1990⟩,
   ⟨2076, 2094, 45, 281, 1583⟩,
   ⟨2015, 1781, 261, 255, 1766⟩,
   ⟨2015, 261, 1255, 483, 1153⟩,
   ⟨2038, 322, 1443, 349, 1025⟩,
   ⟨2038, 2094, 34, 32, 2092⟩,
   ⟨1990, 2154, 88, 327, 1667⟩,
   ⟨1766, 21, 1255, 483, 913⟩,
   ⟨1766, 2038, 356, 1102, 298⟩,
   ⟨1153, 21, 1141, 1170, 35⟩]

private def pencilOutput : List (Fin 2187) :=
  [35, 298, 913, 1667, 2092, 1025, 1153, 1766, 1583, 1990, 1027, 2038, 2015, 2076, 2094, 2154, 261, 1454, 0, 11, 243, 322, 416, 892, 901, 1781, 2022, 21]

/-- The 1170 orientation of direction 41 forces point 21 outside the marked
nine-point fragment. Eighteen explicit translated-line joins from a
hypothetical tenth seed point would put 28 distinct members in its plane. -/
theorem pencil1170_excludes_21 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (cap : ∀ ls : List (Fin 2187), ls.Nodup → (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (s41 : D 41 = 1170)
    (s15 : D 15 = 255)
    (s1443 : D 1443 = 349)
    (s9 : D 9 = 1842)
    (s1256 : D 1256 = 1936)
    (s99 : D 99 = 92)
    (s135 : D 135 = 112)
    (s45 : D 45 = 281)
    (s261 : D 261 = 255)
    (s1255 : D 1255 = 483)
    (s34 : D 34 = 32)
    (s88 : D 88 = 327)
    (s356 : D 356 = 1102)
    (m0 : I.member P 0)
    (m11 : I.member P 11)
    (m243 : I.member P 243)
    (m322 : I.member P 322)
    (m416 : I.member P 416)
    (m892 : I.member P 892)
    (m901 : I.member P 901)
    (m1781 : I.member P 1781)
    (m2022 : I.member P 2022) : ¬ I.member P 21 := by
  intro m21
  obtain ⟨z, col, hz⟩ := C.through (0 : Fin 2187) 41 (by decide)
  have dir : pairAxis 0 41 = 41 := by decide
  change z.val = thirdLabel (D (pairAxis 0 41)) 0 41 at hz
  rw [dir, s41] at hz
  have out : thirdLabel 1170 0 41 = (1141 : Fin 2187).val := by decide
  have zeq : z = (1141 : Fin 2187) := Fin.ext (hz.trans out)
  subst z
  have triple := E.sums 0 41 1141 col
  have total : tripleSum 0 41 1141 = 1170 := by decide
  have s1211 : D 1211 = 1170 := by
    have axis : pairAxis 41 1141 = 1211 := by decide
    have value := triple.2.1
    change D (pairAxis 41 1141) = tripleSum 0 41 1141 at value
    simpa only [axis, total] using value
  have s1141 : D 1141 = 1170 := by
    have axis : pairAxis 1141 0 = 1141 := by decide
    have value := triple.2.2
    change D (pairAxis 1141 0) = tripleSum 0 41 1141 at value
    simpa only [axis, total] using value
  have hs : Facts (fun a : Nat × Nat => D a.1 = a.2) pencilSigns :=
    ⟨s41, s15, s1443, s9, s1256, s99, s1211, s135, s45, s261, s1255, s34, s88, s356, s1141, True.intro⟩
  have hm : Facts (I.member P) pencilSeed :=
    ⟨m0, m11, m243, m322, m416, m892, m901, m1781, m2022, m21, True.intro⟩
  exact capacity_contradiction I D C P 27 cap pencilSigns pencilSteps pencilSeed pencilOutput hs hm
    (by decide) (by decide) (by decide)

end PlaneTranslateCertificate.SignedJoinTrace

#print axioms PlaneTranslateCertificate.SignedJoinTrace.pencil1170_excludes_21
