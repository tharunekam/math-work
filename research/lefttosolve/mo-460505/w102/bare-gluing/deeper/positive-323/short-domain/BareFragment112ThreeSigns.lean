import SignedJoinTrace

namespace PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem other_sides {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (x y z : Fin 2187) (d t : Nat) (hxy : x ≠ y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val)
    (sum : tripleSum x.val y.val z.val = t) :
    D (pairAxis y.val z.val) = t ∧ D (pairAxis z.val x.val) = t := by
  obtain ⟨v, col, h⟩ := C.through x y hxy
  rw [axis, value] at h
  have hz : v = z := Fin.ext (h.trans third)
  have line : I.collinear x y z := hz ▸ col
  have sides := E.sums x y z line
  exact ⟨sides.2.1.trans sum, sides.2.2.trans sum⟩

private def bareSigns112 : List (Nat × Nat) :=
  [(3, 1856), (4, 734), (5, 32), (1413, 1313), (1286, 0), (1256, 1936), (1448, 189), (1443, 349), (82, 92), (1416, 1842), (81, 810), (1313, 189), (137, 472), (27, 32), (749, 1102), (46, 1788)]

private def bare112Steps : List Step :=
  [⟨3, 0, 3, 1856, 1862⟩,
   ⟨8, 0, 4, 734, 735⟩,
   ⟨8, 3, 5, 32, 30⟩,
   ⟨8, 1862, 1413, 1313, 1750⟩,
   ⟨0, 1750, 1286, 0, 1286⟩,
   ⟨30, 1286, 1256, 1936, 1442⟩,
   ⟨3, 1442, 1448, 189, 1780⟩,
   ⟨8, 1442, 1443, 349, 2142⟩,
   ⟨0, 1780, 1256, 1936, 165⟩,
   ⟨30, 1780, 1286, 0, 1226⟩,
   ⟨1862, 1780, 82, 92, 1763⟩,
   ⟨735, 2142, 1416, 1842, 2151⟩,
   ⟨3, 165, 81, 810, 894⟩,
   ⟨1442, 165, 1286, 0, 1915⟩,
   ⟨165, 1226, 1313, 189, 1753⟩,
   ⟨30, 1915, 1313, 189, 1280⟩,
   ⟨1862, 1915, 137, 472, 2161⟩,
   ⟨1750, 1753, 3, 1856, 1305⟩,
   ⟨1780, 1753, 27, 32, 1746⟩,
   ⟨1915, 1753, 81, 810, 457⟩,
   ⟨1286, 1280, 3, 1856, 112⟩,
   ⟨1442, 1280, 81, 810, 2171⟩,
   ⟨1226, 1280, 27, 32, 1282⟩,
   ⟨1442, 2161, 749, 1102, 742⟩,
   ⟨2142, 2161, 46, 1788, 755⟩]

private def bare112End : List (Fin 2187) :=
  [755, 742, 1282, 2171, 112, 457, 1746, 1305, 2161, 1280, 1753, 1915, 894, 2151, 1763, 1226, 165, 2142, 1780, 1442, 1286, 1750, 30, 735, 1862, 0, 3, 8]

/-- In the original specimen 323, the three signed line orbits
D(112)=1313, D(1259)=189 and D(1286)=0 cannot all occur. The original
prescribed signs, a plane through 0,3,8, and capacity 27 are sufficient. -/
theorem specimen323_bare_three_signs_112_1259_1286 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (a3 : D 3 = 1856)
    (a4 : D 4 = 734)
    (a5 : D 5 = 32)
    (a1256 : D 1256 = 1936)
    (a1443 : D 1443 = 349)
    (a82 : D 82 = 92)
    (a1416 : D 1416 = 1842)
    (a81 : D 81 = 810)
    (a137 : D 137 = 472)
    (a27 : D 27 = 32)
    (a749 : D 749 = 1102)
    (a46 : D 46 = 1788)
    (a112 : D 112 = 1313) (a1259 : D 1259 = 189) : D 1286 ≠ 0 := by
  intro a1286
  have f := other_sides I D C E 0 112 1282 112 1313
    (by decide) (by decide) a112 (by decide) (by decide)
  have a1413 : D 1413 = 1313 := f.1
  have h := other_sides I D C E 0 1259 1885 1259 189
    (by decide) (by decide) a1259 (by decide) (by decide)
  have a1448 : D 1448 = 189 := h.1
  have a1313 : D 1313 = 189 := h.2
  obtain ⟨P, h0, h3, h8⟩ := cover 0 3 8
  have signed : Facts (fun a : Nat × Nat => D a.1 = a.2) bareSigns112 :=
    ⟨a3, a4, a5, a1413, a1286, a1256, a1448, a1443, a82, a1416, a81, a1313, a137, a27, a749, a46, True.intro⟩
  have inside : Facts (I.member P) ([0,3,8] : List (Fin 2187)) := ⟨h0,h3,h8,True.intro⟩
  exact capacity_contradiction I D C P 27 (cap P) bareSigns112 bare112Steps [0,3,8]
    bare112End signed inside (by decide) (by decide) (by decide)

end PlaneTranslateCertificate.SignedJoinTrace

#print axioms PlaneTranslateCertificate.SignedJoinTrace.specimen323_bare_three_signs_112_1259_1286
