import ForestSignedClause

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323

/-- The signed sums at the 109 prescribed directions of the bare Bose fragment. -/
def originalSigns : List (Nat × Nat) := [(1, 0), (3, 1856), (4, 734), (5, 32), (9, 1842), (10, 92), (11, 254), (15, 255), (16, 377), (17, 742), (27, 32), (28, 108), (29, 392), (33, 393), (34, 32), (35, 112), (45, 281), (46, 1788), (47, 765), (81, 810), (82, 92), (83, 108), (87, 1936), (88, 327), (89, 112), (99, 92), (100, 1925), (101, 453), (120, 607), (121, 1621), (122, 687), (135, 112), (136, 108), (137, 472), (243, 254), (244, 972), (245, 607), (249, 255), (250, 2098), (251, 327), (261, 255), (262, 254), (263, 281), (282, 472), (283, 687), (284, 453), (297, 999), (298, 2049), (299, 281), (336, 393), (337, 392), (338, 472), (354, 377), (355, 453), (356, 1102), (360, 393), (361, 377), (362, 1095), (363, 392), (364, 2108), (365, 607), (405, 1055), (406, 327), (407, 687), (729, 810), (730, 734), (731, 972), (735, 734), (736, 1095), (737, 742), (747, 742), (748, 765), (749, 1102), (783, 999), (784, 349), (785, 765), (807, 2108), (808, 1621), (809, 650), (891, 810), (892, 483), (893, 1055), (930, 1621), (931, 2098), (932, 2049), (1131, 650), (1132, 483), (1133, 349), (1215, 999), (1216, 972), (1217, 1055), (1254, 1925), (1255, 483), (1256, 1936), (1416, 1842), (1417, 1856), (1418, 2108), (1419, 2098), (1420, 1856), (1421, 1936), (1425, 1842), (1426, 1788), (1427, 1925), (1443, 349), (1444, 2049), (1445, 1788), (1455, 1102), (1456, 650), (1457, 1095)]

/-- Check the trace and its use of the prescribed signs. -/
def accepts (r : Certificate) : Bool :=
  r.checked && r.original.all (fun p => decide (p ∈ originalSigns))

theorem excludes_of_accepts {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (original : ∀ p ∈ originalSigns, D p.1 = p.2)
    (r : Certificate) (ok : accepts r = true)
    (extra : ∀ o ∈ r.families, D o.d = o.total) : False := by
  obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp ok
  apply checked_excludes I D C E cover cap r ht _ extra
  intro p hp
  exact original p (of_decide_eq_true (List.all_eq_true.mp hs p hp))

end PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323
