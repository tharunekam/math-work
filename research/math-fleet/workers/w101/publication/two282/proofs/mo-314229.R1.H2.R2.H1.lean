import OMAReductions.R_mo_314229_R1_H2_R2

/-! Coordinate certificates for both 282-square tilings. Author: @tharunekam. -/
namespace Two282Certificates
open OMA.S_mo_314229

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

private def FitsIn (A : Finset ℕ) (width height : ℕ) : Prop :=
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


namespace Square1

private def keys : List ℕ := [1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100]
private def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 1 => ⟨77, 80, false⟩
  | 3 => ⟨70, 211, false⟩
  | 4 => ⟨272, 277, true⟩
  | 5 => ⟨276, 277, false⟩
  | 10 => ⟨272, 266, true⟩
  | 14 => ⟨74, 136, false⟩
  | 15 => ⟨240, 266, true⟩
  | 16 => ⟨255, 266, false⟩
  | 19 => ⟨79, 61, true⟩
  | 20 => ⟨77, 81, false⟩
  | 21 => ⟨55, 80, false⟩
  | 28 => ⟨224, 153, true⟩
  | 29 => ⟨252, 153, false⟩
  | 34 => ⟨55, 101, true⟩
  | 40 => ⟨98, 61, false⟩
  | 41 => ⟨240, 182, false⟩
  | 42 => ⟨240, 223, true⟩
  | 47 => ⟨234, 0, false⟩
  | 48 => ⟨234, 47, true⟩
  | 49 => ⟨89, 101, false⟩
  | 55 => ⟨0, 80, true⟩
  | 57 => ⟨224, 96, false⟩
  | 60 => ⟨79, 0, true⟩
  | 64 => ⟨74, 150, false⟩
  | 68 => ⟨70, 214, false⟩
  | 70 => ⟨0, 211, true⟩
  | 74 => ⟨0, 136, true⟩
  | 79 => ⟨0, 0, true⟩
  | 85 => ⟨139, 96, true⟩
  | 95 => ⟨139, 0, true⟩
  | 100 => ⟨139, 182, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem realized : FitsIn inventory 282 282 :=
  fits_of_rows keys 282 282 row (by decide +kernel) (by decide +kernel)

end Square1

namespace Square2

private def keys : List ℕ := [1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100]
private def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 1 => ⟨77, 80, false⟩
  | 2 => ⟨72, 211, true⟩
  | 4 => ⟨272, 277, true⟩
  | 5 => ⟨276, 277, false⟩
  | 10 => ⟨272, 266, true⟩
  | 14 => ⟨74, 136, false⟩
  | 15 => ⟨240, 266, true⟩
  | 16 => ⟨255, 266, false⟩
  | 19 => ⟨79, 61, true⟩
  | 20 => ⟨77, 81, false⟩
  | 21 => ⟨55, 80, false⟩
  | 28 => ⟨224, 153, true⟩
  | 29 => ⟨252, 153, false⟩
  | 34 => ⟨55, 101, true⟩
  | 40 => ⟨98, 61, false⟩
  | 41 => ⟨240, 182, false⟩
  | 42 => ⟨240, 223, true⟩
  | 47 => ⟨234, 0, false⟩
  | 48 => ⟨234, 47, true⟩
  | 49 => ⟨89, 101, false⟩
  | 55 => ⟨0, 80, true⟩
  | 57 => ⟨224, 96, false⟩
  | 60 => ⟨79, 0, true⟩
  | 64 => ⟨74, 150, false⟩
  | 67 => ⟨72, 214, true⟩
  | 71 => ⟨0, 211, false⟩
  | 74 => ⟨0, 136, true⟩
  | 79 => ⟨0, 0, true⟩
  | 85 => ⟨139, 96, true⟩
  | 95 => ⟨139, 0, true⟩
  | 100 => ⟨139, 182, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem realized : FitsIn inventory 282 282 :=
  fits_of_rows keys 282 282 row (by decide +kernel) (by decide +kernel)

end Square2

end Two282Certificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_mo_314229_R1_H2_R2.H1 := by
  intro A member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact Two282Certificates.Square1.realized
  · exact Two282Certificates.Square2.realized
