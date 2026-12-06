import SignedJoinTrace

namespace W102.NativeSigned256
open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 8192

private def start_F : List (Fin 2187) := [1722, 1742, 1506]
private def signs_F_0 : List (Nat × Nat) := [(47, 765), (297, 999), (263, 281), (262, 254)]
private def steps_F_0 : List Step := [⟨1742, 1722, 47, 765, 256⟩, ⟨1506, 1722, 297, 999, 21⟩, ⟨1506, 1742, 263, 281, 1524⟩, ⟨21, 256, 262, 254, 13⟩]
private def out_F_0 : List (Fin 2187) := [13, 1524, 21, 256, 1722, 1742, 1506]
private theorem correct_F_0 : replay signs_F_0 steps_F_0 start_F = some out_F_0 := rfl

private def signs_F_4 : List (Nat × Nat) := [(1000, 1780), (15, 255), (735, 734), (17, 742)]
private def steps_F_4 : List Step := [⟨1524, 256, 1000, 1780, 0⟩, ⟨0, 21, 15, 255, 261⟩, ⟨261, 1722, 735, 734, 1721⟩, ⟨261, 256, 17, 742, 981⟩]
private def out_F_4 : List (Fin 2187) := [981, 1721, 261, 0, 13, 1524, 21, 256, 1722, 1742, 1506]
private theorem correct_F_4 : replay signs_F_4 steps_F_4 out_F_0 = some out_F_4 := rfl

private def signs_F_8 : List (Nat × Nat) := [(1254, 1925), (1132, 483), (749, 1102)]
private def steps_F_8 : List Step := [⟨981, 1506, 1254, 1925, 1652⟩, ⟨1652, 261, 1132, 483, 760⟩, ⟨760, 1506, 749, 1102, 1113⟩]
private def out_F_8 : List (Fin 2187) := [1113, 760, 1652, 981, 1721, 261, 0, 13, 1524, 21, 256, 1722, 1742, 1506]
private theorem correct_F_8 : replay signs_F_8 steps_F_8 out_F_4 = some out_F_8 := rfl

private def start_G : List (Fin 2187) := [8, 0, 13]
private def signs_G_0 : List (Nat × Nat) := [(4, 734), (17, 742), (5, 32)]
private def steps_G_0 : List Step := [⟨0, 8, 4, 734, 735⟩, ⟨13, 8, 17, 742, 733⟩, ⟨733, 735, 5, 32, 760⟩]
private def out_G_0 : List (Fin 2187) := [760, 733, 735, 8, 0, 13]
private theorem correct_G_0 : replay signs_G_0 steps_G_0 start_G = some out_G_0 := rfl

private def start_U : List (Fin 2187) := out_F_8 ++ out_G_0.filter (fun x => !out_F_8.contains x)
private def signs_U_0 : List (Nat × Nat) := [(780, 1780), (16, 377), (1417, 1856), (729, 810)]
private def steps_U_0 : List Step := [⟨735, 1506, 780, 1780, 1735⟩, ⟨1735, 1742, 16, 377, 2096⟩, ⟨2096, 261, 1417, 1856, 264⟩, ⟨264, 1722, 729, 810, 1803⟩]
private def out_U_0 : List (Fin 2187) := [1803, 264, 2096, 1735, 1113, 760, 1652, 981, 1721, 261, 0, 13, 1524, 21, 256, 1722, 1742, 1506, 733, 735, 8]
private theorem correct_U_0 : replay signs_U_0 steps_U_0 start_U = some out_U_0 := rfl

private def signs_U_4 : List (Nat × Nat) := [(11, 254), (243, 254), (809, 650), (360, 393)]
private def steps_U_4 : List Step := [⟨264, 256, 11, 254, 499⟩, ⟨264, 21, 243, 254, 5⟩, ⟨264, 1735, 809, 650, 955⟩, ⟨1803, 1524, 360, 393, 1467⟩]
private def out_U_4 : List (Fin 2187) := [1467, 955, 5, 499, 1803, 264, 2096, 1735, 1113, 760, 1652, 981, 1721, 261, 0, 13, 1524, 21, 256, 1722, 1742, 1506, 733, 735, 8]
private theorem correct_U_4 : replay signs_U_4 steps_U_4 out_U_0 = some out_U_4 := rfl

private def signs_U_8 : List (Nat × Nat) := [(780, 1780), (243, 254), (11, 254)]
private def steps_U_8 : List Step := [⟨1803, 1113, 780, 1780, 2032⟩, ⟨499, 13, 243, 254, 507⟩, ⟨5, 13, 11, 254, 248⟩]
private def out_U_8 : List (Fin 2187) := [248, 507, 2032, 1467, 955, 5, 499, 1803, 264, 2096, 1735, 1113, 760, 1652, 981, 1721, 261, 0, 13, 1524, 21, 256, 1722, 1742, 1506, 733, 735, 8]
private theorem correct_U_8 : replay signs_U_8 steps_U_8 out_U_4 = some out_U_8 := rfl

private def start_Q : List (Fin 2187) := [1, 3, 16]
private def signs_Q_0 : List (Nat × Nat) := [(5, 32), (15, 255), (13, 773), (735, 734)]
private def steps_Q_0 : List Step := [⟨3, 1, 5, 32, 28⟩, ⟨16, 1, 15, 255, 250⟩, ⟨16, 3, 13, 773, 763⟩, ⟨763, 28, 735, 734, 33⟩]
private def out_Q_0 : List (Fin 2187) := [33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_0 : replay signs_Q_0 steps_Q_0 start_Q = some out_Q_0 := rfl

private def signs_Q_4 : List (Nat × Nat) := [(35, 112), (47, 765), (298, 2049), (101, 453)]
private def steps_Q_4 : List Step := [⟨33, 1, 35, 112, 87⟩, ⟨33, 16, 47, 765, 737⟩, ⟨33, 250, 298, 2049, 1859⟩, ⟨87, 16, 101, 453, 362⟩]
private def out_Q_4 : List (Fin 2187) := [362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_4 : replay signs_Q_4 steps_Q_4 out_Q_0 = some out_Q_4 := rfl

private def signs_Q_8 : List (Nat × Nat) := [(406, 327), (736, 1095), (1216, 972), (29, 392)]
private def steps_Q_8 : List Step := [⟨87, 250, 406, 327, 2⟩, ⟨737, 1, 736, 1095, 360⟩, ⟨737, 250, 1216, 972, 6⟩, ⟨737, 763, 29, 392, 1091⟩]
private def out_Q_8 : List (Fin 2187) := [1091, 6, 360, 2, 362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_8 : replay signs_Q_8 steps_Q_8 out_Q_4 = some out_Q_8 := rfl

private def signs_Q_12 : List (Nat × Nat) := [(893, 1055), (1421, 1936), (1427, 1925), (1255, 483)]
private def steps_Q_12 : List Step := [⟨737, 87, 893, 1055, 249⟩, ⟨1859, 1, 1421, 1936, 88⟩, ⟨1859, 16, 1427, 1925, 89⟩, ⟨1859, 87, 1255, 483, 736⟩]
private def out_Q_12 : List (Fin 2187) := [736, 89, 88, 249, 1091, 6, 360, 2, 362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_12 : replay signs_Q_12 steps_Q_12 out_Q_8 = some out_Q_12 := rfl

private def signs_Q_16 : List (Nat × Nat) := [(1131, 650), (361, 377), (121, 1621), (1455, 1102)]
private def steps_Q_16 : List Step := [⟨1859, 737, 1131, 650, 361⟩, ⟨362, 1, 361, 377, 17⟩, ⟨362, 250, 121, 1621, 1858⟩, ⟨362, 737, 1455, 1102, 15⟩]
private def out_Q_16 : List (Fin 2187) := [15, 1858, 17, 361, 736, 89, 88, 249, 1091, 6, 360, 2, 362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_16 : replay signs_Q_16 steps_Q_16 out_Q_12 = some out_Q_16 := rfl

private def signs_Q_20 : List (Nat × Nat) := [(807, 2108), (1, 0), (4, 734), (29, 392)]
private def steps_Q_20 : List Step := [⟨362, 1859, 807, 2108, 7⟩, ⟨2, 1, 1, 0, 0⟩, ⟨2, 3, 4, 734, 729⟩, ⟨2, 28, 29, 392, 365⟩]
private def out_Q_20 : List (Fin 2187) := [365, 729, 0, 7, 15, 1858, 17, 361, 736, 89, 88, 249, 1091, 6, 360, 2, 362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_20 : replay signs_Q_20 steps_Q_20 out_Q_16 = some out_Q_20 := rfl

private def signs_Q_24 : List (Nat × Nat) := [(360, 393)]
private def steps_Q_24 : List Step := [⟨2, 362, 360, 393, 35⟩]
private def out_Q_24 : List (Fin 2187) := [35, 365, 729, 0, 7, 15, 1858, 17, 361, 736, 89, 88, 249, 1091, 6, 360, 2, 362, 1859, 737, 87, 33, 763, 250, 28, 1, 3, 16]
private theorem correct_Q_24 : replay signs_Q_24 steps_Q_24 out_Q_20 = some out_Q_24 := rfl

private theorem combined_nodup : out_U_8.Nodup := by decide
private theorem final_nodup : out_Q_24.Nodup := by decide

/-- The 109 original labels of specimen 323 imply the displayed signed exclusion.
Only the listed 36 original label values enter the proof. -/
theorem specimen323_not_signed_256_1780 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed1 : D 1 = 0)
    (signed4 : D 4 = 734)
    (signed5 : D 5 = 32)
    (signed11 : D 11 = 254)
    (signed15 : D 15 = 255)
    (signed16 : D 16 = 377)
    (signed17 : D 17 = 742)
    (signed29 : D 29 = 392)
    (signed35 : D 35 = 112)
    (signed47 : D 47 = 765)
    (signed101 : D 101 = 453)
    (signed121 : D 121 = 1621)
    (signed243 : D 243 = 254)
    (signed262 : D 262 = 254)
    (signed263 : D 263 = 281)
    (signed297 : D 297 = 999)
    (signed298 : D 298 = 2049)
    (signed360 : D 360 = 393)
    (signed361 : D 361 = 377)
    (signed406 : D 406 = 327)
    (signed729 : D 729 = 810)
    (signed735 : D 735 = 734)
    (signed736 : D 736 = 1095)
    (signed749 : D 749 = 1102)
    (signed807 : D 807 = 2108)
    (signed809 : D 809 = 650)
    (signed893 : D 893 = 1055)
    (signed1131 : D 1131 = 650)
    (signed1132 : D 1132 = 483)
    (signed1216 : D 1216 = 972)
    (signed1254 : D 1254 = 1925)
    (signed1255 : D 1255 = 483)
    (signed1417 : D 1417 = 1856)
    (signed1421 : D 1421 = 1936)
    (signed1427 : D 1427 = 1925)
    (signed1455 : D 1455 = 1102)
    : D 256 ≠ 1780 := by
  intro signed256
  obtain ⟨v, col, encoded⟩ := C.through 0 256 (by decide)
  have axis : pairAxis (0 : Fin 2187).val (256 : Fin 2187).val = 256 := rfl
  rw [axis, signed256] at encoded
  have label : thirdLabel 1780 (0 : Fin 2187).val (256 : Fin 2187).val = (1524 : Fin 2187).val := rfl
  have hv : v = 1524 := Fin.ext (encoded.trans label)
  subst v
  have signed1000 : D 1000 = 1780 := (E.sums 0 256 1524 col).2.1
  have signed780 : D 780 = 1780 := (E.sums 0 256 1524 col).2.2
  obtain ⟨F, f1722, f1742, f1506⟩ := cover 1722 1742 1506
  have ready_F : Facts (I.member F) start_F := ⟨f1722, f1742, f1506, True.intro⟩
  have begin_F := facts_mem ready_F
  have sign_F_0 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_F_0 :=
    ⟨signed47, signed297, signed263, signed262, True.intro⟩
  have tested_F_0 := replay_sound I D C F signs_F_0 (facts_mem sign_F_0)
    steps_F_0 start_F out_F_0 begin_F correct_F_0
  have sign_F_4 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_F_4 :=
    ⟨signed1000, signed15, signed735, signed17, True.intro⟩
  have tested_F_4 := replay_sound I D C F signs_F_4 (facts_mem sign_F_4)
    steps_F_4 out_F_0 out_F_4 tested_F_0 correct_F_4
  have sign_F_8 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_F_8 :=
    ⟨signed1254, signed1132, signed749, True.intro⟩
  have tested_F_8 := replay_sound I D C F signs_F_8 (facts_mem sign_F_8)
    steps_F_8 out_F_4 out_F_8 tested_F_4 correct_F_8
  obtain ⟨G, g8, g0, g13⟩ := cover 8 0 13
  have ready_G : Facts (I.member G) start_G := ⟨g8, g0, g13, True.intro⟩
  have begin_G := facts_mem ready_G
  have sign_G_0 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_G_0 :=
    ⟨signed4, signed17, signed5, True.intro⟩
  have tested_G_0 := replay_sound I D C G signs_G_0 (facts_mem sign_G_0)
    steps_G_0 start_G out_G_0 begin_G correct_G_0
  have distinct : F ≠ G := by
    intro eq
    subst G
    have begin_U : ∀ x ∈ start_U, I.member F x := by
      intro x hx
      change x ∈ out_F_8 ++ out_G_0.filter (fun x => !out_F_8.contains x) at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact tested_F_8 x hx
      · exact tested_G_0 x (List.mem_filter.mp hx).1
    have sign_U_0 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_U_0 :=
      ⟨signed780, signed16, signed1417, signed729, True.intro⟩
    have tested_U_0 := replay_sound I D C F signs_U_0 (facts_mem sign_U_0)
      steps_U_0 start_U out_U_0 begin_U correct_U_0
    have sign_U_4 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_U_4 :=
      ⟨signed11, signed243, signed809, signed360, True.intro⟩
    have tested_U_4 := replay_sound I D C F signs_U_4 (facts_mem sign_U_4)
      steps_U_4 out_U_0 out_U_4 tested_U_0 correct_U_4
    have sign_U_8 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_U_8 :=
      ⟨signed780, signed243, signed11, True.intro⟩
    have tested_U_8 := replay_sound I D C F signs_U_8 (facts_mem sign_U_8)
      steps_U_8 out_U_4 out_U_8 tested_U_4 correct_U_8
    have vmax := cap F out_U_8 combined_nodup tested_U_8
    exact (by decide : ¬ (28 ≤ 27)) vmax
  have signed13 : D 13 = 773 := by
    cases (inferInstance : Decidable (D 13 = 773)) with
    | isTrue h => exact h
    | isFalse h =>
      have noncol : ¬ I.collinear 0 13 760 := fun col => h (E.sums 0 13 760 col).1
      exact False.elim (distinct (I.uniquePlane F G 0 13 760
        (tested_F_8 0 (by decide)) (tested_F_8 13 (by decide)) (tested_F_8 760 (by decide))
        (tested_G_0 0 (by decide)) (tested_G_0 13 (by decide)) (tested_G_0 760 (by decide)) noncol))
  obtain ⟨Q, q1, q3, q16⟩ := cover 1 3 16
  have ready_Q : Facts (I.member Q) start_Q := ⟨q1, q3, q16, True.intro⟩
  have begin_Q := facts_mem ready_Q
  have sign_Q_0 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_0 :=
    ⟨signed5, signed15, signed13, signed735, True.intro⟩
  have tested_Q_0 := replay_sound I D C Q signs_Q_0 (facts_mem sign_Q_0)
    steps_Q_0 start_Q out_Q_0 begin_Q correct_Q_0
  have sign_Q_4 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_4 :=
    ⟨signed35, signed47, signed298, signed101, True.intro⟩
  have tested_Q_4 := replay_sound I D C Q signs_Q_4 (facts_mem sign_Q_4)
    steps_Q_4 out_Q_0 out_Q_4 tested_Q_0 correct_Q_4
  have sign_Q_8 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_8 :=
    ⟨signed406, signed736, signed1216, signed29, True.intro⟩
  have tested_Q_8 := replay_sound I D C Q signs_Q_8 (facts_mem sign_Q_8)
    steps_Q_8 out_Q_4 out_Q_8 tested_Q_4 correct_Q_8
  have sign_Q_12 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_12 :=
    ⟨signed893, signed1421, signed1427, signed1255, True.intro⟩
  have tested_Q_12 := replay_sound I D C Q signs_Q_12 (facts_mem sign_Q_12)
    steps_Q_12 out_Q_8 out_Q_12 tested_Q_8 correct_Q_12
  have sign_Q_16 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_16 :=
    ⟨signed1131, signed361, signed121, signed1455, True.intro⟩
  have tested_Q_16 := replay_sound I D C Q signs_Q_16 (facts_mem sign_Q_16)
    steps_Q_16 out_Q_12 out_Q_16 tested_Q_12 correct_Q_16
  have sign_Q_20 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_20 :=
    ⟨signed807, signed1, signed4, signed29, True.intro⟩
  have tested_Q_20 := replay_sound I D C Q signs_Q_20 (facts_mem sign_Q_20)
    steps_Q_20 out_Q_16 out_Q_20 tested_Q_16 correct_Q_20
  have sign_Q_24 : Facts (fun x : Nat × Nat => D x.1 = x.2) signs_Q_24 :=
    ⟨signed360, True.intro⟩
  have tested_Q_24 := replay_sound I D C Q signs_Q_24 (facts_mem sign_Q_24)
    steps_Q_24 out_Q_20 out_Q_24 tested_Q_20 correct_Q_24
  have vmax := cap Q out_Q_24 final_nodup tested_Q_24
  exact (by decide : ¬ (28 ≤ 27)) vmax

end W102.NativeSigned256

#print axioms W102.NativeSigned256.specimen323_not_signed_256_1780
