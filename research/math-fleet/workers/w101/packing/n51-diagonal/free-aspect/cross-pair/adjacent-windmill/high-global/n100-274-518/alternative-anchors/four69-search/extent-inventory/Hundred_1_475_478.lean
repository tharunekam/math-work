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
  | 1 => ⟨77, 328, false⟩
  | 2 => ⟨220, 339, false⟩
  | 3 => ⟨235, 310, false⟩
  | 4 => ⟨235, 305, true⟩
  | 5 => ⟨212, 281, true⟩
  | 8 => ⟨235, 296, true⟩
  | 9 => ⟨67, 328, false⟩
  | 10 => ⟨0, 0, true⟩
  | 14 => ⟨195, 346, false⟩
  | 15 => ⟨217, 281, false⟩
  | 16 => ⟨196, 360, true⟩
  | 17 => ⟨49, 328, false⟩
  | 19 => ⟨0, 425, false⟩
  | 20 => ⟨220, 318, true⟩
  | 21 => ⟨131, 436, false⟩
  | 22 => ⟨212, 296, false⟩
  | 24 => ⟨195, 322, false⟩
  | 25 => ⟨365, 382, false⟩
  | 26 => ⟨212, 254, true⟩
  | 28 => ⟨212, 346, true⟩
  | 29 => ⟨334, 382, false⟩
  | 32 => ⟨435, 401, false⟩
  | 33 => ⟨0, 444, true⟩
  | 34 => ⟨93, 325, false⟩
  | 35 => ⟨86, 443, false⟩
  | 36 => ⟨297, 375, false⟩
  | 37 => ⟨48, 388, false⟩
  | 39 => ⟨93, 359, true⟩
  | 40 => ⟨435, 433, true⟩
  | 42 => ⟨153, 436, false⟩
  | 43 => ⟨49, 345, false⟩
  | 44 => ⟨86, 399, false⟩
  | 47 => ⟨0, 378, false⟩
  | 48 => ⟨298, 326, true⟩
  | 49 => ⟨0, 328, true⟩
  | 51 => ⟨143, 322, false⟩
  | 52 => ⟨33, 425, false⟩
  | 53 => ⟨421, 154, false⟩
  | 54 => ⟨421, 99, true⟩
  | 55 => ⟨346, 326, true⟩
  | 56 => ⟨294, 178, false⟩
  | 57 => ⟨240, 318, false⟩
  | 58 => ⟨416, 267, false⟩
  | 59 => ⟨416, 207, true⟩
  | 60 => ⟨234, 178, true⟩
  | 63 => ⟨132, 373, false⟩
  | 64 => ⟨351, 170, false⟩
  | 67 => ⟨297, 411, false⟩
  | 68 => ⟨143, 254, false⟩
  | 69 => ⟨74, 255, true⟩
  | 70 => ⟨365, 407, true⟩
  | 71 => ⟨349, 99, false⟩
  | 73 => ⟨0, 255, false⟩
  | 74 => ⟨401, 326, true⟩
  | 76 => ⟨157, 178, false⟩
  | 77 => ⟨79, 177, false⟩
  | 78 => ⟨0, 177, false⟩
  | 79 => ⟨243, 239, false⟩
  | 82 => ⟨267, 95, true⟩
  | 83 => ⟨10, 0, false⟩
  | 84 => ⟨95, 91, true⟩
  | 87 => ⟨179, 91, false⟩
  | 90 => ⟨187, 0, false⟩
  | 91 => ⟨95, 0, false⟩
  | 92 => ⟨323, 234, false⟩
  | 94 => ⟨0, 83, false⟩
  | 95 => ⟨278, 0, false⟩
  | 99 => ⟨374, 0, false⟩
  | 100 => ⟨196, 377, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_475_by_478 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 6150 = 475 * 478 ∧
      FitsIn A 350 350 ∧ FitsIn B 475 478 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 475 478 secondRow (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_475_by_478

end W101.HundredOblongs
