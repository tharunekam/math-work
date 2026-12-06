import ForestSignedClause

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- The prescribed specimen 323 signed entries actually used by these five traces. -/
def originalDirections : List (Nat × Nat) :=
  [(3, 1856), (5, 32), (9, 1842), (11, 254), (15, 255), (16, 377), (17, 742), (28, 108), (29, 392), (33, 393), (34, 32), (35, 112), (45, 281), (47, 765), (81, 810), (82, 92), (87, 1936), (89, 112), (99, 92), (100, 1925), (101, 453), (120, 607), (122, 687), (137, 472), (243, 254), (244, 972), (249, 255), (250, 2098), (261, 255), (262, 254), (263, 281), (283, 687), (284, 453), (297, 999), (298, 2049), (336, 393), (338, 472), (360, 393), (362, 1095), (365, 607), (406, 327), (407, 687), (735, 734), (783, 999), (784, 349), (785, 765), (808, 1621), (891, 810), (892, 483), (1131, 650), (1132, 483), (1216, 972), (1217, 1055), (1254, 1925), (1255, 483), (1256, 1936), (1425, 1842), (1426, 1788), (1443, 349), (1445, 1788), (1455, 1102), (1456, 650), (1457, 1095)]

private def case48P1006 : Certificate where
  original := originalDirections
  families := [⟨48, 1006, 48, 985⟩]
  a := 0
  b := 122
  c := 101
  joins :=
    [⟨122, 0, 122, 687, 568⟩,
     ⟨101, 0, 101, 453, 355⟩,
     ⟨101, 122, 48, 1006, 1056⟩,
     ⟨568, 101, 262, 254, 587⟩,
     ⟨355, 122, 263, 281, 140⟩,
     ⟨1056, 355, 785, 765, 338⟩,
     ⟨338, 0, 338, 472, 137⟩,
     ⟨338, 122, 297, 999, 824⟩,
     ⟨137, 101, 45, 281, 397⟩,
     ⟨137, 568, 298, 2049, 1671⟩,
     ⟨137, 140, 3, 1856, 1915⟩,
     ⟨824, 568, 985, 1006, 616⟩,
     ⟨824, 1056, 262, 254, 813⟩,
     ⟨1915, 1671, 244, 972, 215⟩,
     ⟨616, 122, 262, 254, 608⟩,
     ⟨616, 355, 261, 255, 376⟩,
     ⟨813, 397, 1256, 1936, 735⟩,
     ⟨608, 215, 336, 393, 584⟩,
     ⟨376, 1915, 891, 810, 1834⟩,
     ⟨376, 215, 407, 687, 459⟩,
     ⟨735, 0, 735, 734, 8⟩,
     ⟨584, 568, 16, 377, 200⟩,
     ⟨1834, 0, 1445, 1788, 65⟩,
     ⟨1834, 338, 808, 1621, 298⟩,
     ⟨1834, 137, 1255, 483, 783⟩]

/-- The signed orbit with direction 48 and total 1006 forces 28 distinct points in one plane. -/
theorem specimen323_excludes_48_1006 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (bare : ∀ p ∈ originalDirections, D p.1 = p.2) : D 48 ≠ 1006 := by
  intro assumed
  apply checked_excludes I D C E cover cap case48P1006 (by decide) bare
  intro o ho
  change o ∈ [⟨48, 1006, 48, 985⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact assumed

private def case102P481 : Certificate where
  original := originalDirections
  families := [⟨102, 481, 102, 379⟩]
  a := 0
  b := 137
  c := 29
  joins :=
    [⟨137, 0, 137, 472, 338⟩,
     ⟨29, 0, 29, 392, 363⟩,
     ⟨363, 338, 28, 108, 418⟩,
     ⟨418, 137, 365, 607, 379⟩,
     ⟨379, 0, 379, 481, 102⟩,
     ⟨102, 338, 263, 281, 120⟩,
     ⟨120, 0, 120, 607, 487⟩,
     ⟨120, 363, 243, 254, 131⟩,
     ⟨120, 418, 379, 481, 195⟩,
     ⟨487, 137, 379, 481, 589⟩,
     ⟨131, 29, 102, 481, 324⟩,
     ⟨131, 102, 29, 392, 438⟩,
     ⟨324, 379, 29, 392, 661⟩,
     ⟨324, 487, 406, 327, 248⟩,
     ⟨438, 195, 243, 254, 206⟩,
     ⟨661, 418, 243, 254, 426⟩,
     ⟨661, 589, 99, 92, 579⟩,
     ⟨248, 418, 100, 1925, 2018⟩,
     ⟨206, 29, 102, 481, 258⟩,
     ⟨426, 589, 406, 327, 350⟩,
     ⟨426, 324, 102, 481, 703⟩,
     ⟨579, 338, 244, 972, 1066⟩,
     ⟨579, 363, 297, 999, 1065⟩,
     ⟨579, 418, 407, 687, 701⟩,
     ⟨579, 379, 284, 453, 308⟩]

/-- The signed orbit with direction 102 and total 481 forces 28 distinct points in one plane. -/
theorem specimen323_excludes_102_481 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (bare : ∀ p ∈ originalDirections, D p.1 = p.2) : D 102 ≠ 481 := by
  intro assumed
  apply checked_excludes I D C E cover cap case102P481 (by decide) bare
  intro o ho
  change o ∈ [⟨102, 481, 102, 379⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact assumed

private def case102P623 : Certificate where
  original := originalDirections
  families := [⟨102, 623, 102, 557⟩]
  a := 0
  b := 45
  c := 33
  joins :=
    [⟨45, 0, 45, 281, 263⟩,
     ⟨33, 0, 33, 393, 360⟩,
     ⟨33, 45, 15, 255, 294⟩,
     ⟨294, 263, 34, 32, 267⟩,
     ⟨294, 360, 102, 623, 5⟩,
     ⟨5, 0, 5, 32, 27⟩,
     ⟨27, 45, 9, 1842, 1797⟩,
     ⟨27, 33, 3, 1856, 1805⟩,
     ⟨1805, 1797, 17, 742, 338⟩,
     ⟨338, 0, 338, 472, 137⟩,
     ⟨338, 263, 102, 623, 61⟩,
     ⟨338, 360, 34, 32, 333⟩,
     ⟨61, 33, 28, 108, 116⟩,
     ⟨61, 5, 34, 32, 59⟩,
     ⟨61, 27, 34, 32, 34⟩,
     ⟨61, 1805, 1445, 1788, 42⟩,
     ⟨333, 263, 100, 1925, 2085⟩,
     ⟨333, 61, 365, 607, 303⟩,
     ⟨116, 27, 89, 112, 62⟩,
     ⟨116, 1805, 1254, 1925, 43⟩,
     ⟨59, 0, 34, 32, 54⟩,
     ⟨59, 33, 35, 112, 113⟩,
     ⟨59, 1797, 1457, 1095, 1519⟩,
     ⟨59, 338, 360, 393, 2⟩,
     ⟨59, 137, 87, 1936, 1833⟩]

/-- The signed orbit with direction 102 and total 623 forces 28 distinct points in one plane. -/
theorem specimen323_excludes_102_623 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (bare : ∀ p ∈ originalDirections, D p.1 = p.2) : D 102 ≠ 623 := by
  intro assumed
  apply checked_excludes I D C E cover cap case102P623 (by decide) bare
  intro o ho
  change o ∈ [⟨102, 623, 102, 557⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact assumed

private def case102P1872 : Certificate where
  original := originalDirections
  families := [⟨102, 1872, 102, 1806⟩]
  a := 0
  b := 45
  c := 29
  joins :=
    [⟨45, 0, 45, 281, 263⟩,
     ⟨29, 0, 29, 392, 363⟩,
     ⟨29, 45, 11, 254, 288⟩,
     ⟨288, 263, 28, 108, 343⟩,
     ⟨288, 363, 102, 1872, 2067⟩,
     ⟨2067, 263, 1445, 1788, 298⟩,
     ⟨298, 0, 298, 2049, 1835⟩,
     ⟨1835, 29, 1389, 1872, 131⟩,
     ⟨1835, 2067, 262, 254, 1824⟩,
     ⟨131, 363, 262, 254, 120⟩,
     ⟨1824, 363, 735, 734, 1823⟩,
     ⟨120, 0, 120, 607, 487⟩,
     ⟨1823, 0, 1456, 650, 1131⟩,
     ⟨1823, 120, 1216, 972, 1579⟩,
     ⟨1131, 1835, 785, 765, 1087⟩,
     ⟨1579, 2067, 250, 2098, 891⟩,
     ⟨1579, 487, 1455, 1102, 1955⟩,
     ⟨891, 0, 891, 810, 162⟩,
     ⟨162, 487, 407, 687, 41⟩,
     ⟨41, 45, 16, 377, 399⟩,
     ⟨41, 120, 82, 92, 48⟩,
     ⟨41, 1579, 892, 483, 1053⟩,
     ⟨399, 343, 34, 32, 397⟩,
     ⟨48, 45, 3, 1856, 1799⟩,
     ⟨48, 29, 17, 742, 776⟩]

/-- The signed orbit with direction 102 and total 1872 forces 28 distinct points in one plane. -/
theorem specimen323_excludes_102_1872 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (bare : ∀ p ∈ originalDirections, D p.1 = p.2) : D 102 ≠ 1872 := by
  intro assumed
  apply checked_excludes I D C E cover cap case102P1872 (by decide) bare
  intro o ho
  change o ∈ [⟨102, 1872, 102, 1806⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact assumed

private def case367P1965 : Certificate where
  original := originalDirections
  families := [⟨367, 1965, 367, 1934⟩]
  a := 0
  b := 81
  c := 64
  joins :=
    [⟨81, 0, 81, 810, 729⟩,
     ⟨64, 0, 47, 765, 785⟩,
     ⟨785, 81, 947, 1965, 1426⟩,
     ⟨785, 729, 28, 108, 865⟩,
     ⟨1426, 0, 1426, 1788, 1445⟩,
     ⟨1426, 64, 1443, 349, 2129⟩,
     ⟨865, 81, 784, 349, 1914⟩,
     ⟨2129, 785, 1425, 1842, 2120⟩,
     ⟨2129, 865, 1345, 1965, 1485⟩,
     ⟨1914, 64, 1345, 1965, 350⟩,
     ⟨1485, 0, 783, 999, 1701⟩,
     ⟨1485, 1445, 1132, 483, 553⟩,
     ⟨350, 1445, 1131, 650, 2134⟩,
     ⟨553, 64, 249, 255, 559⟩,
     ⟨559, 81, 362, 1095, 1295⟩,
     ⟨1295, 729, 283, 687, 970⟩,
     ⟨1295, 865, 338, 472, 1348⟩,
     ⟨1295, 1701, 1255, 483, 406⟩,
     ⟨1348, 1426, 87, 1936, 173⟩,
     ⟨1348, 1701, 1445, 1788, 1766⟩,
     ⟨406, 0, 406, 327, 167⟩,
     ⟨173, 0, 100, 1925, 1779⟩,
     ⟨173, 64, 137, 472, 265⟩,
     ⟨173, 406, 263, 281, 191⟩,
     ⟨1766, 64, 1217, 1055, 1604⟩]

/-- The signed orbit with direction 367 and total 1965 forces 28 distinct points in one plane. -/
theorem specimen323_excludes_367_1965 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (bare : ∀ p ∈ originalDirections, D p.1 = p.2) : D 367 ≠ 1965 := by
  intro assumed
  apply checked_excludes I D C E cover cap case367P1965 (by decide) bare
  intro o ho
  change o ∈ [⟨367, 1965, 367, 1934⟩] at ho
  have eq := List.mem_singleton.mp ho
  subst o
  exact assumed

end PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil

#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil.specimen323_excludes_48_1006
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil.specimen323_excludes_102_481
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil.specimen323_excludes_102_623
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil.specimen323_excludes_102_1872
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.Pencil.specimen323_excludes_367_1965
