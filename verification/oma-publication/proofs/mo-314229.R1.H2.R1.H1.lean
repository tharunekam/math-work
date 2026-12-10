import OMAReductions.R_mo_314229_R1_H2_R1

/-!
Exact coordinate certificates for the four 31-oblong 350-square inventories.
The layouts resolve one four-way contact in W101's 31-oblong square,
boards-0375.json entry 58, original Git blob
9958780b6c23f191996a10324e1b53139ed07367.
Every bound, separation and area equality is checked by the Lean kernel.
Author: @tharunekam.
-/

namespace Four350Certificates
open OMA.S_mo_314229

private structure Packing (A : Finset ℕ) (s : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → Bool
  bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
    y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k
  area : (∑ k ∈ A, k * (k + 1)) = s * s

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

private def bounded (row : ℕ → Entry) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ 350 ∧
    (row k).y + ht k (row k).upright ≤ 350)

private def separated (row : ℕ → Entry) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

private def ofRows (keys : List ℕ) (row : ℕ → Entry)
    (hb : keys.all (bounded row) = true)
    (hs : keys.all (fun k => keys.all (separated row k)) = true)
    (ha : (∑ k ∈ keys.toFinset, k * (k + 1)) = 350 * 350) :
    Packing keys.toFinset 350 where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separated at v
    exact (of_decide_eq_true v).resolve_left hne
  area := ha

namespace Inventory1

private def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 26, 30, 31, 39, 41, 45, 46, 50, 61, 62, 65, 66, 73, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
private def labels : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 6 => ⟨261, 256, false⟩
  | 7 => ⟨192, 256, true⟩
  | 11 => ⟨61, 288, true⟩
  | 12 => ⟨253, 96, false⟩
  | 13 => ⟨98, 183, false⟩
  | 18 => ⟨192, 90, false⟩
  | 23 => ⟨187, 67, false⟩
  | 26 => ⟨46, 261, true⟩
  | 30 => ⟨199, 256, true⟩
  | 31 => ⟨229, 256, false⟩
  | 39 => ⟨72, 261, false⟩
  | 41 => ⟨211, 67, false⟩
  | 45 => ⟨0, 196, false⟩
  | 46 => ⟨0, 241, true⟩
  | 50 => ⟨61, 300, false⟩
  | 61 => ⟨0, 288, true⟩
  | 62 => ⟨199, 287, true⟩
  | 65 => ⟨46, 196, false⟩
  | 66 => ⟨187, 0, true⟩
  | 73 => ⟨192, 108, false⟩
  | 75 => ⟨192, 181, false⟩
  | 80 => ⟨112, 183, true⟩
  | 81 => ⟨268, 181, false⟩
  | 84 => ⟨266, 96, true⟩
  | 86 => ⟨112, 264, false⟩
  | 88 => ⟨261, 262, false⟩
  | 89 => ⟨98, 0, true⟩
  | 93 => ⟨98, 90, false⟩
  | 96 => ⟨253, 0, false⟩
  | 97 => ⟨0, 0, false⟩
  | 98 => ⟨0, 97, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def firstPacking : Packing labels 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Inventory1

namespace Inventory2

private def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 41, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 85, 86, 88, 89, 93, 96, 97, 98]
private def labels : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def firstPacking : Packing labels 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Inventory2

namespace Inventory3

private def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
private def labels : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def firstPacking : Packing labels 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Inventory3

namespace Inventory4

private def keys : List ℕ := [6, 7, 11, 12, 13, 19, 24, 27, 30, 31, 38, 42, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
private def labels : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def firstPacking : Packing labels 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Inventory4

end Four350Certificates

open OMA.S_mo_314229

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_314229_R1_H2_R1.H1 := by
  intro A member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl
  · let p := Four350Certificates.Inventory1.firstPacking
    exact ⟨p.x, p.y, p.r, p.bounds, p.sep⟩
  · let p := Four350Certificates.Inventory2.firstPacking
    exact ⟨p.x, p.y, p.r, p.bounds, p.sep⟩
  · let p := Four350Certificates.Inventory3.firstPacking
    exact ⟨p.x, p.y, p.r, p.bounds, p.sep⟩
  · let p := Four350Certificates.Inventory4.firstPacking
    exact ⟨p.x, p.y, p.r, p.bounds, p.sep⟩
