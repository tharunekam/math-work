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

private def firstKeys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]

private def firstRow : ℕ → Entry
  | 6 => ⟨261, 256, false⟩
  | 7 => ⟨192, 256, true⟩
  | 11 => ⟨254, 97, true⟩
  | 12 => ⟨61, 288, false⟩
  | 13 => ⟨98, 183, false⟩
  | 18 => ⟨192, 90, true⟩
  | 23 => ⟨187, 66, true⟩
  | 27 => ⟨46, 261, false⟩
  | 30 => ⟨199, 256, true⟩
  | 31 => ⟨229, 256, false⟩
  | 38 => ⟨74, 261, true⟩
  | 43 => ⟨210, 66, false⟩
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

private def secondKeys : List ℕ := [1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 82, 83, 85, 87, 90, 91, 92, 94, 95, 99, 100]

private def secondRow : ℕ → Entry
  | 1 => ⟨289, 166, false⟩
  | 2 => ⟨144, 279, false⟩
  | 3 => ⟨99, 468, false⟩
  | 4 => ⟨95, 468, true⟩
  | 5 => ⟨165, 324, false⟩
  | 8 => ⟨242, 214, false⟩
  | 9 => ⟨327, 225, false⟩
  | 10 => ⟨251, 214, false⟩
  | 14 => ⟨163, 248, true⟩
  | 15 => ⟨163, 263, true⟩
  | 16 => ⟨384, 321, false⟩
  | 17 => ⟨224, 21, false⟩
  | 19 => ⟨384, 301, true⟩
  | 20 => ⟨384, 280, true⟩
  | 21 => ⟨224, 0, false⟩
  | 22 => ⟨224, 38, true⟩
  | 24 => ⟨138, 170, true⟩
  | 25 => ⟨54, 257, false⟩
  | 26 => ⟨54, 230, true⟩
  | 28 => ⟨214, 373, true⟩
  | 29 => ⟨211, 248, true⟩
  | 32 => ⟨178, 248, false⟩
  | 33 => ⟨346, 202, false⟩
  | 34 => ⟨215, 402, false⟩
  | 35 => ⟨215, 436, true⟩
  | 36 => ⟨346, 165, true⟩
  | 37 => ⟨165, 334, true⟩
  | 39 => ⟨202, 334, false⟩
  | 40 => ⟨432, 348, false⟩
  | 41 => ⟨391, 348, true⟩
  | 42 => ⟨144, 281, true⟩
  | 44 => ⟨330, 63, true⟩
  | 47 => ⟨242, 166, true⟩
  | 48 => ⟨165, 373, false⟩
  | 49 => ⟨95, 279, true⟩
  | 51 => ⟨332, 291, false⟩
  | 52 => ⟨162, 421, false⟩
  | 53 => ⟨0, 230, false⟩
  | 54 => ⟨186, 280, false⟩
  | 55 => ⟨327, 235, true⟩
  | 56 => ⟨330, 108, true⟩
  | 57 => ⟨289, 167, true⟩
  | 58 => ⟨80, 135, true⟩
  | 59 => ⟨332, 342, true⟩
  | 60 => ⟨78, 74, true⟩
  | 63 => ⟨310, 0, false⟩
  | 64 => ⟨246, 0, true⟩
  | 67 => ⟨95, 400, true⟩
  | 68 => ⟨404, 280, false⟩
  | 69 => ⟨250, 402, true⟩
  | 70 => ⟨95, 329, true⟩
  | 71 => ⟨319, 402, false⟩
  | 73 => ⟨75, 0, true⟩
  | 74 => ⟨0, 0, false⟩
  | 76 => ⟨148, 0, true⟩
  | 77 => ⟨0, 74, false⟩
  | 78 => ⟨163, 170, false⟩
  | 79 => ⟨0, 151, false⟩
  | 82 => ⟨391, 390, true⟩
  | 83 => ⟨80, 195, true⟩
  | 85 => ⟨242, 225, true⟩
  | 87 => ⟨386, 100, true⟩
  | 90 => ⟨242, 311, true⟩
  | 91 => ⟨382, 188, true⟩
  | 92 => ⟨138, 77, true⟩
  | 94 => ⟨0, 283, false⟩
  | 95 => ⟨0, 377, true⟩
  | 99 => ⟨374, 0, true⟩
  | 100 => ⟨230, 65, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_in_350_and_473_by_473 :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 100 ∧
      (∑ k ∈ A, k * (k + 1)) = 350 * 350 ∧
      (∑ k ∈ B, k * (k + 1)) + 2829 = 473 * 473 ∧
      FitsIn A 350 350 ∧ FitsIn B 473 473 := by
  refine ⟨firstKeys.toFinset, secondKeys.toFinset, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact fits_of_rows firstKeys 350 350 firstRow (by decide +kernel) (by decide +kernel)
  · exact fits_of_rows secondKeys 473 473 secondRow (by decide +kernel) (by decide +kernel)

#print axioms pack_in_350_and_473_by_473

end W101.HundredOblongs
