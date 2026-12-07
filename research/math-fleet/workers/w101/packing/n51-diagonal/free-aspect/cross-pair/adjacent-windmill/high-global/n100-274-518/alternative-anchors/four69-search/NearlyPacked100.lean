import OMAReductions.R_mo_314229_R1

/-!
A 350-square and a 470-square accommodate every numbered oblong from 1 to 100
except 74. The second square has exactly 74 * 75 units of unused area.
Coordinates are the W101 first board number 4 and the independently checked
partial 470-board obtained from source layout 19.
-/
namespace W101.NearlyPacked100
open OMA.S_mo_314229

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

def Fits (A : Finset ℕ) (side : ℕ) : Prop :=
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ side ∧ y k + ht k (r k) ≤ side) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

private def bounded (side : ℕ) (row : ℕ → Entry) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ side ∧
    (row k).y + ht k (row k).upright ≤ side)

private def separated (row : ℕ → Entry) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

private theorem fits_of_rows (keys : List ℕ) (side : ℕ) (row : ℕ → Entry)
    (hb : keys.all (bounded side row) = true)
    (hs : keys.all (fun k => keys.all (separated row k)) = true) :
    Fits keys.toFinset side := by
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_⟩
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  · intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separated at v
    exact (of_decide_eq_true v).resolve_left hne

private def firstKeys : List ℕ := [6, 7, 11, 12, 13, 19, 24, 27, 30, 31, 38, 42, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]

private def firstRow : ℕ → Entry
  | 6 => ⟨261, 256, false⟩
  | 7 => ⟨192, 256, true⟩
  | 11 => ⟨254, 97, true⟩
  | 12 => ⟨61, 288, false⟩
  | 13 => ⟨98, 183, false⟩
  | 19 => ⟨192, 90, false⟩
  | 24 => ⟨187, 66, false⟩
  | 27 => ⟨46, 261, false⟩
  | 30 => ⟨199, 256, true⟩
  | 31 => ⟨229, 256, false⟩
  | 38 => ⟨74, 261, true⟩
  | 42 => ⟨212, 66, true⟩
  | 45 => ⟨0, 196, false⟩
  | 46 => ⟨0, 241, true⟩
  | 50 => ⟨61, 300, false⟩
  | 61 => ⟨0, 288, true⟩
  | 62 => ⟨199, 287, true⟩
  | 65 => ⟨46, 196, false⟩
  | 66 => ⟨187, 0, false⟩
  | 72 => ⟨192, 109, false⟩
  | 75 => ⟨192, 181, false⟩
  | 80 => ⟨112, 183, true⟩
  | 81 => ⟨268, 181, false⟩
  | 84 => ⟨265, 97, false⟩
  | 86 => ⟨112, 264, false⟩
  | 88 => ⟨261, 262, false⟩
  | 89 => ⟨98, 0, true⟩
  | 93 => ⟨98, 90, false⟩
  | 96 => ⟨254, 0, true⟩
  | 97 => ⟨0, 0, false⟩
  | 98 => ⟨0, 97, true⟩
  | _ => ⟨0, 0, false⟩

private def secondKeys : List ℕ := [1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 82, 83, 85, 87, 90, 91, 92, 94, 95, 99, 100]

private def secondRow : ℕ → Entry
  | 1 => ⟨329, 230, true⟩
  | 2 => ⟨212, 373, true⟩
  | 3 => ⟨412, 312, false⟩
  | 4 => ⟨56, 161, true⟩
  | 5 => ⟨56, 156, false⟩
  | 8 => ⟨459, 324, false⟩
  | 9 => ⟨459, 314, true⟩
  | 10 => ⟨459, 332, true⟩
  | 14 => ⟨62, 156, false⟩
  | 15 => ⟨226, 47, false⟩
  | 16 => ⟨242, 213, false⟩
  | 17 => ⟨224, 213, false⟩
  | 18 => ⟨329, 212, false⟩
  | 20 => ⟨56, 170, false⟩
  | 21 => ⟨348, 212, true⟩
  | 22 => ⟨226, 24, true⟩
  | 23 => ⟨226, 0, true⟩
  | 25 => ⟨387, 284, true⟩
  | 26 => ⟨212, 376, true⟩
  | 28 => ⟨412, 284, false⟩
  | 29 => ⟨441, 284, true⟩
  | 32 => ⟨217, 247, true⟩
  | 33 => ⟨213, 403, false⟩
  | 34 => ⟨213, 436, false⟩
  | 35 => ⟨181, 247, false⟩
  | 36 => ⟨163, 336, true⟩
  | 37 => ⟨199, 336, false⟩
  | 39 => ⟨141, 247, false⟩
  | 40 => ⟨329, 234, true⟩
  | 41 => ⟨322, 170, true⟩
  | 43 => ⟨95, 280, true⟩
  | 44 => ⟨138, 286, false⟩
  | 47 => ⟨224, 165, true⟩
  | 48 => ⟨163, 373, false⟩
  | 49 => ⟨163, 421, false⟩
  | 51 => ⟨271, 164, true⟩
  | 52 => ⟨325, 64, false⟩
  | 53 => ⟨325, 116, true⟩
  | 54 => ⟨183, 282, false⟩
  | 55 => ⟨0, 156, false⟩
  | 56 => ⟨0, 211, true⟩
  | 57 => ⟨329, 284, false⟩
  | 58 => ⟨328, 341, false⟩
  | 59 => ⟨78, 135, false⟩
  | 60 => ⟨78, 74, true⟩
  | 63 => ⟨249, 0, true⟩
  | 64 => ⟨312, 0, false⟩
  | 67 => ⟨95, 330, false⟩
  | 68 => ⟨95, 397, true⟩
  | 69 => ⟨248, 399, true⟩
  | 70 => ⟨317, 399, true⟩
  | 71 => ⟨387, 315, false⟩
  | 73 => ⟨76, 0, true⟩
  | 76 => ⟨0, 0, true⟩
  | 77 => ⟨149, 0, true⟩
  | 78 => ⟨0, 77, true⟩
  | 79 => ⟨249, 229, false⟩
  | 82 => ⟨141, 165, false⟩
  | 83 => ⟨387, 386, true⟩
  | 85 => ⟨56, 194, true⟩
  | 87 => ⟨138, 78, false⟩
  | 90 => ⟨238, 308, true⟩
  | 91 => ⟨378, 0, false⟩
  | 92 => ⟨378, 91, true⟩
  | 94 => ⟨0, 280, false⟩
  | 95 => ⟨0, 374, true⟩
  | 99 => ⟨226, 64, true⟩
  | 100 => ⟨369, 184, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem all_except_74 :
    ∃ A B : Finset ℕ,
      Disjoint A B ∧ A ∪ B = (Finset.Icc 1 100).erase 74 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 74 * 75 = 470 * 470 ∧
      Fits A 350 ∧ Fits B 470 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 470 secondRow (by decide +kernel) (by decide +kernel)

#print axioms all_except_74

end W101.NearlyPacked100
