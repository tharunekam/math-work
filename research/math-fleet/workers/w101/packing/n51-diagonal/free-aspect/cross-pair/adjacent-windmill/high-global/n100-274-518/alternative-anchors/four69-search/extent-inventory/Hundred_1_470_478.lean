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

private def secondRow : ℕ → Entry
  | 1 => ⟨0, 0, true⟩
  | 2 => ⟨202, 293, false⟩
  | 3 => ⟨188, 346, false⟩
  | 4 => ⟨198, 293, true⟩
  | 5 => ⟨66, 322, true⟩
  | 8 => ⟨188, 338, false⟩
  | 9 => ⟨188, 328, true⟩
  | 10 => ⟨202, 295, false⟩
  | 14 => ⟨214, 309, false⟩
  | 15 => ⟨214, 293, true⟩
  | 16 => ⟨198, 305, true⟩
  | 17 => ⟨48, 322, false⟩
  | 19 => ⟨209, 353, true⟩
  | 20 => ⟨353, 386, false⟩
  | 21 => ⟨188, 353, true⟩
  | 22 => ⟨71, 319, false⟩
  | 24 => ⟨328, 386, false⟩
  | 25 => ⟨425, 408, false⟩
  | 26 => ⟨0, 419, false⟩
  | 28 => ⟨0, 445, true⟩
  | 29 => ⟨198, 323, true⟩
  | 32 => ⟨198, 260, true⟩
  | 33 => ⟨125, 442, true⟩
  | 34 => ⟨158, 442, true⟩
  | 35 => ⟨94, 319, false⟩
  | 36 => ⟨292, 373, true⟩
  | 37 => ⟨49, 384, false⟩
  | 39 => ⟨86, 437, true⟩
  | 40 => ⟨91, 354, false⟩
  | 42 => ⟨49, 341, true⟩
  | 43 => ⟨87, 394, false⟩
  | 44 => ⟨425, 433, false⟩
  | 47 => ⟨0, 322, false⟩
  | 48 => ⟨279, 325, false⟩
  | 49 => ⟨0, 369, true⟩
  | 51 => ⟨228, 324, true⟩
  | 52 => ⟨417, 138, false⟩
  | 53 => ⟨417, 84, true⟩
  | 54 => ⟨415, 190, false⟩
  | 55 => ⟨132, 328, false⟩
  | 56 => ⟨299, 176, false⟩
  | 57 => ⟨28, 421, false⟩
  | 58 => ⟨356, 175, false⟩
  | 59 => ⟨132, 383, false⟩
  | 60 => ⟨328, 325, true⟩
  | 63 => ⟨68, 255, true⟩
  | 64 => ⟨292, 410, true⟩
  | 67 => ⟨131, 260, true⟩
  | 68 => ⟨0, 253, true⟩
  | 69 => ⟨356, 408, true⟩
  | 70 => ⟨230, 253, true⟩
  | 71 => ⟨0, 182, false⟩
  | 73 => ⟨72, 182, false⟩
  | 74 => ⟨224, 179, false⟩
  | 76 => ⟨340, 99, false⟩
  | 77 => ⟨262, 99, false⟩
  | 78 => ⟨146, 181, true⟩
  | 79 => ⟨391, 244, true⟩
  | 82 => ⟨388, 325, true⟩
  | 83 => ⟨179, 95, true⟩
  | 84 => ⟨385, 0, false⟩
  | 87 => ⟨91, 94, false⟩
  | 90 => ⟨0, 92, false⟩
  | 91 => ⟨300, 233, true⟩
  | 92 => ⟨1, 0, false⟩
  | 94 => ⟨94, 0, false⟩
  | 95 => ⟨189, 0, false⟩
  | 99 => ⟨285, 0, false⟩
  | 100 => ⟨192, 376, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_470_by_478 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 3760 = 470 * 478 ∧
      FitsIn A 350 350 ∧ FitsIn B 470 478 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 470 478 secondRow (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_470_by_478

end W101.HundredOblongs
