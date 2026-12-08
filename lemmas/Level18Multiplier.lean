import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 18 of the exponent of 53. -/
namespace Level18Multiplier

open Unitary53OddPaths

private theorem prime_100139009 : Nat.Prime 100139009 :=
  Repeated53Levels.prime_of_lucas 100139009 3 7 [(2, 19), (191, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 191))
    (by decide +kernel) (by decide +kernel)

private theorem prime_103284737 : Nat.Prime 103284737 :=
  Repeated53Levels.prime_of_lucas 103284737 3 7 [(2, 19), (197, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem prime_218628097 : Nat.Prime 218628097 :=
  Repeated53Levels.prime_of_lucas 218628097 5 7 [(2, 19), (3, 1), (139, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_907018241 : Nat.Prime 907018241 :=
  Repeated53Levels.prime_of_lucas 907018241 3 8 [(2, 20), (5, 1), (173, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 173))
    (by decide +kernel) (by decide +kernel)

private theorem prime_96337 : Nat.Prime 96337 :=
  Repeated53Levels.prime_of_lucas 96337 5 5 [(2, 4), (3, 3), (223, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1163558287 : Nat.Prime 1163558287 :=
  Repeated53Levels.prime_of_lucas 1163558287 3 8 [(2, 1), (3, 2), (11, 1), (61, 1), (96337, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_96337)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1709178881 : Nat.Prime 1709178881 :=
  Repeated53Levels.prime_of_lucas 1709178881 3 8 [(2, 21), (5, 1), (163, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3304062977 : Nat.Prime 3304062977 :=
  Repeated53Levels.prime_of_lucas 3304062977 3 8 [(2, 20), (23, 1), (137, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4153409537 : Nat.Prime 4153409537 :=
  Repeated53Levels.prime_of_lucas 4153409537 3 8 [(2, 20), (17, 1), (233, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11026825217 : Nat.Prime 11026825217 :=
  Repeated53Levels.prime_of_lucas 11026825217 3 9 [(2, 22), (11, 1), (239, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11975262209 : Nat.Prime 11975262209 :=
  Repeated53Levels.prime_of_lucas 11975262209 3 9 [(2, 19), (7, 1), (13, 1), (251, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 251))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28694806529 : Nat.Prime 28694806529 :=
  Repeated53Levels.prime_of_lucas 28694806529 3 9 [(2, 19), (229, 1), (239, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 229)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37641781249 : Nat.Prime 37641781249 :=
  Repeated53Levels.prime_of_lucas 37641781249 13 9 [(2, 21), (3, 1), (31, 1), (193, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

private theorem prime_66885517313 : Nat.Prime 66885517313 :=
  Repeated53Levels.prime_of_lucas 66885517313 3 9 [(2, 20), (227, 1), (281, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 227)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315847999 : Nat.Prime 315847999 :=
  Repeated53Levels.prime_of_lucas 315847999 3 8 [(2, 1), (3, 6), (17, 1), (12743, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 12743))
    (by decide +kernel) (by decide +kernel)

private theorem prime_73908431767 : Nat.Prime 73908431767 :=
  Repeated53Levels.prime_of_lucas 73908431767 3 10 [(2, 1), (3, 2), (13, 1), (315847999, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_315847999)
    (by decide +kernel) (by decide +kernel)

private theorem prime_854051782657 : Nat.Prime 854051782657 :=
  Repeated53Levels.prime_of_lucas 854051782657 5 10 [(2, 18), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1149633036289 : Nat.Prime 1149633036289 :=
  Repeated53Levels.prime_of_lucas 1149633036289 7 11 [(2, 19), (3, 4), (11, 1), (23, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1708103565313 : Nat.Prime 1708103565313 :=
  Repeated53Levels.prime_of_lucas 1708103565313 5 11 [(2, 19), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_167621 : Nat.Prime 167621 :=
  Repeated53Levels.prime_of_lucas 167621 3 5 [(2, 2), (5, 1), (17, 2), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18438311 : Nat.Prime 18438311 :=
  Repeated53Levels.prime_of_lucas 18438311 22 7 [(2, 1), (5, 1), (11, 1), (167621, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_167621)
    (by decide +kernel) (by decide +kernel)

private theorem prime_368766221 : Nat.Prime 368766221 :=
  Repeated53Levels.prime_of_lucas 368766221 2 8 [(2, 2), (5, 1), (18438311, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_18438311)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6512411462861 : Nat.Prime 6512411462861 :=
  Repeated53Levels.prime_of_lucas 6512411462861 2 11 [(2, 2), (5, 1), (883, 1), (368766221, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 883)
      · exact prime_368766221)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7464222720001 : Nat.Prime 7464222720001 :=
  Repeated53Levels.prime_of_lucas 7464222720001 7 11 [(2, 19), (3, 2), (5, 4), (2531, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 2531))
    (by decide +kernel) (by decide +kernel)

private theorem prime_65124114628609 : Nat.Prime 65124114628609 :=
  Repeated53Levels.prime_of_lucas 65124114628609 38 12 [(2, 19), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 3001))
    (by decide +kernel) (by decide +kernel)

private theorem prime_72984420155393 : Nat.Prime 72984420155393 :=
  Repeated53Levels.prime_of_lucas 72984420155393 3 12 [(2, 20), (109, 1), (113, 1), (5651, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 113)
      · exact (by norm_num : Nat.Prime 5651))
    (by decide +kernel) (by decide +kernel)

private theorem prime_108489720987649 : Nat.Prime 108489720987649 :=
  Repeated53Levels.prime_of_lucas 108489720987649 19 12 [(2, 19), (3, 2), (7, 1), (11, 1), (13, 1), (103, 1), (223, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem prime_130248229257217 : Nat.Prime 130248229257217 :=
  Repeated53Levels.prime_of_lucas 130248229257217 10 12 [(2, 20), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 3001))
    (by decide +kernel) (by decide +kernel)

private theorem prime_157129325936641 : Nat.Prime 157129325936641 :=
  Repeated53Levels.prime_of_lucas 157129325936641 26 12 [(2, 19), (3, 5), (5, 1), (31, 1), (73, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_234089 : Nat.Prime 234089 :=
  Repeated53Levels.prime_of_lucas 234089 6 5 [(2, 3), (29, 1), (1009, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 1009))
    (by decide +kernel) (by decide +kernel)

private theorem prime_420841353904129 : Nat.Prime 420841353904129 :=
  Repeated53Levels.prime_of_lucas 420841353904129 17 13 [(2, 19), (3, 3), (127, 1), (234089, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127)
      · exact prime_234089)
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 17, 19, 71, 107, 269, 347, 1597, 2447, 100139009, 103284737, 218628097, 907018241, 1163558287, 1709178881, 3304062977, 4153409537, 11026825217, 11975262209, 28694806529, 37641781249, 66885517313, 73908431767, 854051782657, 1149633036289, 1708103565313, 6512411462861, 7464222720001, 65124114628609, 72984420155393, 108489720987649, 130248229257217, 157129325936641, 420841353904129]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 269), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 347), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1597), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 2447), by decide, by decide⟩
  · exact ⟨prime_100139009, by decide, by decide⟩
  · exact ⟨prime_103284737, by decide, by decide⟩
  · exact ⟨prime_218628097, by decide, by decide⟩
  · exact ⟨prime_907018241, by decide, by decide⟩
  · exact ⟨prime_1163558287, by decide, by decide⟩
  · exact ⟨prime_1709178881, by decide, by decide⟩
  · exact ⟨prime_3304062977, by decide, by decide⟩
  · exact ⟨prime_4153409537, by decide, by decide⟩
  · exact ⟨prime_11026825217, by decide, by decide⟩
  · exact ⟨prime_11975262209, by decide, by decide⟩
  · exact ⟨prime_28694806529, by decide, by decide⟩
  · exact ⟨prime_37641781249, by decide, by decide⟩
  · exact ⟨prime_66885517313, by decide, by decide⟩
  · exact ⟨prime_73908431767, by decide, by decide⟩
  · exact ⟨prime_854051782657, by decide, by decide⟩
  · exact ⟨prime_1149633036289, by decide, by decide⟩
  · exact ⟨prime_1708103565313, by decide, by decide⟩
  · exact ⟨prime_6512411462861, by decide, by decide⟩
  · exact ⟨prime_7464222720001, by decide, by decide⟩
  · exact ⟨prime_65124114628609, by decide, by decide⟩
  · exact ⟨prime_72984420155393, by decide, by decide⟩
  · exact ⟨prime_108489720987649, by decide, by decide⟩
  · exact ⟨prime_130248229257217, by decide, by decide⟩
  · exact ⟨prime_157129325936641, by decide, by decide⟩
  · exact ⟨prime_420841353904129, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([9, 19, 73, 107, 109, 113, 127, 137, 139, 163, 173, 191, 193, 197, 223, 227, 229, 233, 239, 251] : List ℕ),
      n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 7464222720001) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*9) 7464222720001 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1708103565313) (p := 2447) (r := 3)
      [854051782657, 1163558287, 2447] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*19) 1708103565313 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 130248229257217) (p := 5) (s := 6512411462861) (r := 3)
      [65124114628609, 5] [65124114628609, 6512411462861] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*73) 130248229257217 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 1149633036289) (p := 1149633036289) (s := 19) (r := 5)
      [] [19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*107) 1149633036289 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 157129325936641) (p := 17) (r := 3)
      [73908431767, 1597, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*109) 157129325936641 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 72984420155393) (p := 72984420155393) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*113) 72984420155393 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 420841353904129) (p := 5) (s := 347) (r := 3)
      [5] [347] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*127) 420841353904129 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 3304062977) (p := 269) (r := 3)
      [269] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*137) 3304062977 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 218628097) (p := 218628097) (r := 19)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*139) 218628097 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1709178881) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*163) 1709178881 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 907018241) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*173) 907018241 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 100139009) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*191) 100139009 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 37641781249) (p := 37641781249) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*193) 37641781249 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 103284737) (p := 103284737) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*197) 103284737 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 108489720987649) (p := 108489720987649) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*223) 108489720987649 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 66885517313) (p := 66885517313) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*227) 66885517313 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 28694806529) (p := 28694806529) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*229) 28694806529 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 4153409537) (p := 4153409537) (s := 5) (r := 3)
      [] [19, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*233) 4153409537 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 11026825217) (p := 11026825217) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*239) 11026825217 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 11975262209) (p := 11975262209) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*251) 11975262209 7
      (by norm_num) (by norm_num) (by decide +kernel)

end Level18Multiplier
