import SquareCertificate

namespace SunA154258.ExtremalLucas

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem prime_2 : Nat.Prime 2 := Nat.prime_two

private theorem prime_3 : Nat.Prime 3 := by
  apply SquareCertificate.certified 3 2 2 [2]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    all_goals first | exact prime_2
  · decide +kernel

private theorem prime_5 : Nat.Prime 5 := by
  apply SquareCertificate.certified 5 2 3 [2, 2]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2
  · decide +kernel

private theorem prime_7 : Nat.Prime 7 := by
  apply SquareCertificate.certified 7 3 3 [2, 3]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel

private theorem prime_11 : Nat.Prime 11 := by
  apply SquareCertificate.certified 11 2 4 [2, 5]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2 | exact prime_5
  · decide +kernel

private theorem prime_13 : Nat.Prime 13 := by
  apply SquareCertificate.certified 13 2 4 [2, 2, 3]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel

private theorem prime_17 : Nat.Prime 17 := by
  apply SquareCertificate.certified 17 3 5 [2, 2, 2, 2]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_2
  · decide +kernel

private theorem prime_19 : Nat.Prime 19 := by
  apply SquareCertificate.certified 19 2 5 [2, 3, 3]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel

private theorem prime_23 : Nat.Prime 23 := by
  apply SquareCertificate.certified 23 5 5 [2, 11]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2 | exact prime_11
  · decide +kernel

private theorem prime_29 : Nat.Prime 29 := by
  apply SquareCertificate.certified 29 2 5 [2, 2, 7]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_7
  · decide +kernel

private theorem prime_31 : Nat.Prime 31 := by
  apply SquareCertificate.certified 31 3 5 [2, 3, 5]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5
  · decide +kernel

private theorem prime_47 : Nat.Prime 47 := by
  apply SquareCertificate.certified 47 5 6 [2, 23]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2 | exact prime_23
  · decide +kernel

private theorem prime_59 : Nat.Prime 59 := by
  apply SquareCertificate.certified 59 2 6 [2, 29]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_2 | exact prime_29
  · decide +kernel

private theorem prime_61 : Nat.Prime 61 := by
  apply SquareCertificate.certified 61 2 6 [2, 2, 3, 5]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5
  · decide +kernel

private theorem prime_137 : Nat.Prime 137 := by
  apply SquareCertificate.certified 137 3 8 [2, 2, 2, 17]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_17
  · decide +kernel

private theorem prime_139 : Nat.Prime 139 := by
  apply SquareCertificate.certified 139 2 8 [2, 3, 23]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_23
  · decide +kernel

private theorem prime_367 : Nat.Prime 367 := by
  apply SquareCertificate.certified 367 6 9 [2, 3, 61]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_61
  · decide +kernel

private theorem prime_631 : Nat.Prime 631 := by
  apply SquareCertificate.certified 631 3 10 [2, 3, 3, 5, 7]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7
  · decide +kernel

private theorem prime_823 : Nat.Prime 823 := by
  apply SquareCertificate.certified 823 3 10 [2, 3, 137]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_137
  · decide +kernel

private theorem prime_1889 : Nat.Prime 1889 := by
  apply SquareCertificate.certified 1889 3 11 [2, 2, 2, 2, 2, 59]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_59
  · decide +kernel

private theorem prime_2129 : Nat.Prime 2129 := by
  apply SquareCertificate.certified 2129 3 12 [2, 2, 2, 2, 7, 19]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_19
  · decide +kernel

private theorem prime_29629 : Nat.Prime 29629 := by
  apply SquareCertificate.certified 29629 7 15 [2, 2, 3, 3, 823]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_823
  · decide +kernel

private theorem prime_328687 : Nat.Prime 328687 := by
  apply SquareCertificate.certified 328687 5 19 [2, 3, 29, 1889]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_29 | exact prime_1889
  · decide +kernel

theorem prime_1972123 : Nat.Prime 1972123 := by
  apply SquareCertificate.certified 1972123 2 21 [2, 3, 328687]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_328687
  · decide +kernel

private theorem prime_2631271 : Nat.Prime 2631271 := by
  apply SquareCertificate.certified 2631271 11 22 [2, 3, 5, 139, 631]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_139 | exact prime_631
  · decide +kernel

theorem prime_3887434512859 : Nat.Prime 3887434512859 := by
  apply SquareCertificate.certified 3887434512859 2 42 [2, 3, 13, 13, 31, 47, 2631271]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_13 | exact prime_31 | exact prime_47 | exact prime_2631271
  · decide +kernel

theorem prime_3889269173497 : Nat.Prime 3889269173497 := by
  apply SquareCertificate.certified 3889269173497 10 42 [2, 2, 2, 3, 7, 367, 2129, 29629]
  · apply List.forall_iff_forall_mem.mpr
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_367 | exact prime_2129 | exact prime_29629
  · decide +kernel

#print axioms prime_1972123
#print axioms prime_3887434512859
#print axioms prime_3889269173497
end SunA154258.ExtremalLucas
