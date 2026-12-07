import OMAReductions.R_mo_314229_R1

/-! Integral packings of the complete 100-oblong prefix in two prescribed rectangles. -/
namespace W101.HundredOblongs
open OMA.S_mo_314229

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

def FitsIn (A : Finset ℕ) (width height : ℕ) : Prop :=
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ width ∧ y k + ht k (r k) ≤ height) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

private def bounded (width height : ℕ) (row : ℕ → Entry) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ width ∧
    (row k).y + ht k (row k).upright ≤ height)

private def separated (row : ℕ → Entry) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

private theorem fits_of_rows (keys : List ℕ) (width height : ℕ) (row : ℕ → Entry)
    (hb : keys.all (bounded width height row) = true)
    (hs : keys.all (fun k => keys.all (separated row k)) = true) :
    FitsIn keys.toFinset width height := by
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_⟩
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  · intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separated at v
    exact (of_decide_eq_true v).resolve_left hne

private def firstKeys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 41, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 85, 86, 88, 89, 93, 96, 97, 98]

private def firstRow : ℕ → Entry
  | 6 => ⟨261, 256, false⟩
  | 7 => ⟨192, 256, true⟩
  | 11 => ⟨253, 96, true⟩
  | 12 => ⟨61, 288, false⟩
  | 13 => ⟨98, 183, false⟩
  | 18 => ⟨192, 90, false⟩
  | 23 => ⟨187, 67, false⟩
  | 27 => ⟨46, 261, false⟩
  | 30 => ⟨199, 256, true⟩
  | 31 => ⟨229, 256, false⟩
  | 38 => ⟨74, 261, true⟩
  | 41 => ⟨211, 67, false⟩
  | 45 => ⟨0, 196, false⟩
  | 46 => ⟨0, 241, true⟩
  | 50 => ⟨61, 300, false⟩
  | 61 => ⟨0, 288, true⟩
  | 62 => ⟨199, 287, true⟩
  | 65 => ⟨46, 196, false⟩
  | 66 => ⟨187, 0, true⟩
  | 72 => ⟨192, 108, true⟩
  | 75 => ⟨192, 181, false⟩
  | 80 => ⟨112, 183, true⟩
  | 81 => ⟨268, 181, false⟩
  | 85 => ⟨264, 96, false⟩
  | 86 => ⟨112, 264, false⟩
  | 88 => ⟨261, 262, false⟩
  | 89 => ⟨98, 0, true⟩
  | 93 => ⟨98, 90, false⟩
  | 96 => ⟨253, 0, false⟩
  | 97 => ⟨0, 0, false⟩
  | 98 => ⟨0, 97, true⟩
  | _ => ⟨0, 0, false⟩

private def secondKeys : List ℕ := [1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 82, 83, 84, 87, 90, 91, 92, 94, 95, 99, 100]

private def secondRow470x477 : ℕ → Entry
  | 1 => ⟨0, 0, true⟩
  | 2 => ⟨203, 293, false⟩
  | 3 => ⟨188, 346, false⟩
  | 4 => ⟨199, 293, true⟩
  | 5 => ⟨66, 323, true⟩
  | 8 => ⟨188, 338, false⟩
  | 9 => ⟨188, 328, true⟩
  | 10 => ⟨203, 295, false⟩
  | 14 => ⟨215, 309, false⟩
  | 15 => ⟨215, 293, true⟩
  | 16 => ⟨199, 305, true⟩
  | 17 => ⟨48, 323, false⟩
  | 19 => ⟨209, 353, true⟩
  | 20 => ⟨71, 319, false⟩
  | 21 => ⟨188, 353, true⟩
  | 22 => ⟨353, 385, false⟩
  | 24 => ⟨328, 385, false⟩
  | 25 => ⟨425, 407, false⟩
  | 26 => ⟨0, 420, false⟩
  | 28 => ⟨0, 446, true⟩
  | 29 => ⟨199, 323, true⟩
  | 32 => ⟨199, 260, true⟩
  | 33 => ⟨125, 442, true⟩
  | 34 => ⟨158, 442, true⟩
  | 35 => ⟨92, 319, false⟩
  | 36 => ⟨292, 372, true⟩
  | 37 => ⟨49, 383, false⟩
  | 39 => ⟨86, 437, true⟩
  | 40 => ⟨91, 354, false⟩
  | 42 => ⟨49, 340, true⟩
  | 43 => ⟨87, 394, false⟩
  | 44 => ⟨425, 432, false⟩
  | 47 => ⟨0, 323, false⟩
  | 48 => ⟨279, 324, false⟩
  | 49 => ⟨0, 370, true⟩
  | 51 => ⟨228, 324, true⟩
  | 52 => ⟨417, 138, false⟩
  | 53 => ⟨417, 84, true⟩
  | 54 => ⟨415, 190, false⟩
  | 55 => ⟨132, 328, false⟩
  | 56 => ⟨299, 177, false⟩
  | 57 => ⟨28, 420, false⟩
  | 58 => ⟨356, 175, false⟩
  | 59 => ⟨132, 383, false⟩
  | 60 => ⟨328, 324, true⟩
  | 63 => ⟨68, 256, false⟩
  | 64 => ⟨292, 409, true⟩
  | 67 => ⟨132, 260, true⟩
  | 68 => ⟨0, 254, true⟩
  | 69 => ⟨356, 407, true⟩
  | 70 => ⟨231, 253, true⟩
  | 71 => ⟨0, 183, false⟩
  | 73 => ⟨72, 183, false⟩
  | 74 => ⟨224, 179, false⟩
  | 76 => ⟨340, 99, false⟩
  | 77 => ⟨263, 99, true⟩
  | 78 => ⟨146, 181, true⟩
  | 79 => ⟨391, 244, true⟩
  | 82 => ⟨388, 324, true⟩
  | 83 => ⟨180, 95, true⟩
  | 84 => ⟨385, 0, false⟩
  | 87 => ⟨92, 94, false⟩
  | 90 => ⟨301, 233, true⟩
  | 91 => ⟨0, 92, false⟩
  | 92 => ⟨1, 0, false⟩
  | 94 => ⟨94, 0, false⟩
  | 95 => ⟨189, 0, false⟩
  | 99 => ⟨285, 0, false⟩
  | 100 => ⟨192, 376, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_470_by_477 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 3290 = 470 * 477 ∧
      FitsIn A 350 350 ∧ FitsIn B 470 477 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 470 477 secondRow470x477 (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_470_by_477

private def secondRow473x472 : ℕ → Entry
  | 1 => ⟨289, 166, false⟩
  | 2 => ⟨144, 279, false⟩
  | 3 => ⟨95, 468, true⟩
  | 4 => ⟨98, 468, false⟩
  | 5 => ⟨164, 326, false⟩
  | 8 => ⟨326, 224, false⟩
  | 9 => ⟨242, 214, false⟩
  | 10 => ⟨252, 214, false⟩
  | 14 => ⟨163, 248, true⟩
  | 15 => ⟨163, 263, true⟩
  | 16 => ⟨386, 318, false⟩
  | 17 => ⟨386, 280, true⟩
  | 19 => ⟨386, 298, true⟩
  | 20 => ⟨225, 23, false⟩
  | 21 => ⟨225, 43, false⟩
  | 22 => ⟨225, 0, true⟩
  | 24 => ⟨138, 168, true⟩
  | 25 => ⟨54, 256, false⟩
  | 26 => ⟨54, 229, true⟩
  | 28 => ⟨212, 371, true⟩
  | 29 => ⟨211, 248, true⟩
  | 32 => ⟨178, 248, false⟩
  | 33 => ⟨347, 199, false⟩
  | 34 => ⟨347, 164, true⟩
  | 35 => ⟨214, 400, false⟩
  | 36 => ⟨214, 435, true⟩
  | 37 => ⟨164, 332, true⟩
  | 39 => ⟨201, 332, false⟩
  | 40 => ⟨433, 347, true⟩
  | 42 => ⟨390, 347, false⟩
  | 43 => ⟨329, 64, false⟩
  | 44 => ⟨144, 281, true⟩
  | 47 => ⟨242, 166, true⟩
  | 48 => ⟨164, 371, true⟩
  | 49 => ⟨95, 279, true⟩
  | 51 => ⟨163, 420, true⟩
  | 52 => ⟨188, 280, false⟩
  | 53 => ⟨0, 229, false⟩
  | 54 => ⟨331, 288, false⟩
  | 55 => ⟨326, 232, true⟩
  | 56 => ⟨329, 107, true⟩
  | 57 => ⟨289, 167, false⟩
  | 58 => ⟨331, 342, false⟩
  | 59 => ⟨79, 135, true⟩
  | 60 => ⟨78, 74, true⟩
  | 63 => ⟨311, 0, true⟩
  | 64 => ⟨247, 0, true⟩
  | 67 => ⟨405, 280, false⟩
  | 68 => ⟨95, 399, true⟩
  | 69 => ⟨95, 329, true⟩
  | 70 => ⟨250, 400, true⟩
  | 71 => ⟨320, 400, true⟩
  | 73 => ⟨75, 0, true⟩
  | 74 => ⟨0, 0, false⟩
  | 76 => ⟨148, 0, false⟩
  | 77 => ⟨0, 74, false⟩
  | 78 => ⟨0, 151, false⟩
  | 79 => ⟨163, 168, true⟩
  | 82 => ⟨391, 389, true⟩
  | 83 => ⟨80, 195, true⟩
  | 84 => ⟨242, 224, true⟩
  | 87 => ⟨385, 100, false⟩
  | 90 => ⟨241, 309, true⟩
  | 91 => ⟨138, 76, true⟩
  | 92 => ⟨381, 187, true⟩
  | 94 => ⟨0, 378, false⟩
  | 95 => ⟨0, 282, true⟩
  | 99 => ⟨374, 0, true⟩
  | 100 => ⟨229, 65, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_473_by_472 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 2356 = 473 * 472 ∧
      FitsIn A 350 350 ∧ FitsIn B 473 472 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 473 472 secondRow473x472 (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_473_by_472

private def secondRow474x471 : ℕ → Entry
  | 1 => ⟨288, 165, false⟩
  | 2 => ⟨144, 279, false⟩
  | 3 => ⟨95, 467, true⟩
  | 4 => ⟨98, 467, false⟩
  | 5 => ⟨164, 325, false⟩
  | 8 => ⟨325, 223, false⟩
  | 9 => ⟨252, 213, false⟩
  | 10 => ⟨241, 213, false⟩
  | 14 => ⟨162, 247, true⟩
  | 15 => ⟨162, 262, true⟩
  | 16 => ⟨386, 317, false⟩
  | 17 => ⟨386, 279, true⟩
  | 19 => ⟨386, 297, true⟩
  | 20 => ⟨225, 0, false⟩
  | 21 => ⟨225, 43, false⟩
  | 22 => ⟨225, 20, true⟩
  | 24 => ⟨138, 167, true⟩
  | 25 => ⟨53, 256, false⟩
  | 26 => ⟨53, 229, true⟩
  | 28 => ⟨213, 369, true⟩
  | 29 => ⟨210, 247, true⟩
  | 32 => ⟨177, 247, false⟩
  | 33 => ⟨346, 199, false⟩
  | 34 => ⟨346, 165, false⟩
  | 35 => ⟨214, 399, false⟩
  | 36 => ⟨214, 434, true⟩
  | 37 => ⟨203, 332, false⟩
  | 39 => ⟨164, 332, true⟩
  | 40 => ⟨433, 347, true⟩
  | 42 => ⟨390, 347, false⟩
  | 43 => ⟨144, 281, true⟩
  | 44 => ⟨330, 64, false⟩
  | 47 => ⟨241, 165, true⟩
  | 48 => ⟨164, 372, false⟩
  | 49 => ⟨95, 279, true⟩
  | 51 => ⟨162, 420, false⟩
  | 52 => ⟨0, 229, false⟩
  | 53 => ⟨187, 279, false⟩
  | 54 => ⟨331, 287, false⟩
  | 55 => ⟨325, 232, false⟩
  | 56 => ⟨330, 108, true⟩
  | 57 => ⟨288, 166, false⟩
  | 58 => ⟨331, 341, false⟩
  | 59 => ⟨79, 135, true⟩
  | 60 => ⟨78, 74, true⟩
  | 63 => ⟨312, 0, true⟩
  | 64 => ⟨247, 0, false⟩
  | 67 => ⟨95, 399, true⟩
  | 68 => ⟨405, 279, false⟩
  | 69 => ⟨95, 329, true⟩
  | 70 => ⟨250, 399, true⟩
  | 71 => ⟨320, 399, true⟩
  | 73 => ⟨75, 0, true⟩
  | 74 => ⟨0, 0, false⟩
  | 76 => ⟨148, 0, false⟩
  | 77 => ⟨0, 74, false⟩
  | 78 => ⟨0, 151, false⟩
  | 79 => ⟨162, 167, true⟩
  | 82 => ⟨391, 389, false⟩
  | 83 => ⟨79, 195, true⟩
  | 84 => ⟨241, 223, true⟩
  | 87 => ⟨386, 100, false⟩
  | 90 => ⟨241, 308, true⟩
  | 91 => ⟨138, 76, false⟩
  | 92 => ⟨381, 187, false⟩
  | 94 => ⟨0, 377, false⟩
  | 95 => ⟨0, 281, true⟩
  | 99 => ⟨375, 0, true⟩
  | 100 => ⟨230, 64, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_474_by_471 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 2354 = 474 * 471 ∧
      FitsIn A 350 350 ∧ FitsIn B 474 471 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 474 471 secondRow474x471 (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_474_by_471

end W101.HundredOblongs
