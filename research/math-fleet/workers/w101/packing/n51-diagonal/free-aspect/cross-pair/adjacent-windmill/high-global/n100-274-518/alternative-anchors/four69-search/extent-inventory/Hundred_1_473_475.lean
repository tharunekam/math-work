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
  | 1 => ⟨204, 292, false⟩
  | 2 => ⟨0, 0, true⟩
  | 3 => ⟨188, 344, false⟩
  | 4 => ⟨200, 292, true⟩
  | 5 => ⟨66, 322, true⟩
  | 8 => ⟨188, 336, false⟩
  | 9 => ⟨188, 326, true⟩
  | 10 => ⟨204, 293, false⟩
  | 14 => ⟨216, 308, false⟩
  | 15 => ⟨216, 292, true⟩
  | 16 => ⟨200, 303, true⟩
  | 17 => ⟨48, 322, false⟩
  | 19 => ⟨209, 352, true⟩
  | 20 => ⟨355, 385, false⟩
  | 21 => ⟨188, 352, true⟩
  | 22 => ⟨71, 318, false⟩
  | 24 => ⟨330, 385, false⟩
  | 25 => ⟨428, 406, false⟩
  | 26 => ⟨0, 419, false⟩
  | 28 => ⟨0, 445, true⟩
  | 29 => ⟨200, 322, true⟩
  | 32 => ⟨200, 259, true⟩
  | 33 => ⟨124, 439, true⟩
  | 34 => ⟨94, 318, false⟩
  | 35 => ⟨157, 439, true⟩
  | 36 => ⟨294, 372, true⟩
  | 37 => ⟨49, 382, false⟩
  | 39 => ⟨85, 435, true⟩
  | 40 => ⟨92, 352, false⟩
  | 42 => ⟨49, 340, false⟩
  | 43 => ⟨87, 392, false⟩
  | 44 => ⟨428, 431, false⟩
  | 47 => ⟨0, 322, false⟩
  | 48 => ⟨281, 324, false⟩
  | 49 => ⟨0, 369, true⟩
  | 51 => ⟨229, 323, false⟩
  | 52 => ⟨418, 137, false⟩
  | 53 => ⟨418, 84, false⟩
  | 54 => ⟨133, 326, false⟩
  | 55 => ⟨417, 189, false⟩
  | 56 => ⟨28, 419, false⟩
  | 57 => ⟨300, 176, false⟩
  | 58 => ⟨358, 175, false⟩
  | 59 => ⟨133, 380, false⟩
  | 60 => ⟨330, 324, true⟩
  | 63 => ⟨68, 255, false⟩
  | 64 => ⟨294, 409, true⟩
  | 67 => ⟨132, 259, false⟩
  | 68 => ⟨0, 253, true⟩
  | 69 => ⟨358, 406, false⟩
  | 70 => ⟨232, 252, true⟩
  | 71 => ⟨0, 182, false⟩
  | 73 => ⟨72, 182, false⟩
  | 74 => ⟨225, 178, false⟩
  | 76 => ⟨341, 99, false⟩
  | 77 => ⟨263, 99, false⟩
  | 78 => ⟨146, 181, false⟩
  | 79 => ⟨394, 244, true⟩
  | 82 => ⟨390, 324, false⟩
  | 83 => ⟨179, 95, false⟩
  | 84 => ⟨386, 0, false⟩
  | 87 => ⟨91, 94, false⟩
  | 90 => ⟨0, 92, false⟩
  | 91 => ⟨302, 233, false⟩
  | 92 => ⟨2, 0, false⟩
  | 94 => ⟨95, 0, false⟩
  | 95 => ⟨190, 0, false⟩
  | 99 => ⟨286, 0, false⟩
  | 100 => ⟨193, 374, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_473_by_475 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 3775 = 473 * 475 ∧
      FitsIn A 350 350 ∧ FitsIn B 473 475 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 473 475 secondRow (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_473_by_475

end W101.HundredOblongs
