import OMAReductions.R_mo_314229_R1

/-!
Two 282-square tilings share a 350-square first board. In either case the
remaining 38 oblongs have the area of a 376-square. Together these boards
use the full inventory from 1 to 100.
Author: @tharunekam.
-/

namespace OMA.R_mo_314229_R1_H2_R2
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


private theorem assemble {N g : ℕ} (f : ℕ → Fin (g+2)) (t : Fin (g+2) → ℕ)
    (area : ∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k*(k+1)) =
      (2*(t i+1)) * (2*(t i+1)))
    (pack : ∀ i, FitsIn ((Finset.Icc 1 N).filter (fun k => f k = i)) (2*(t i+1)) (2*(t i+1))) :
    OMA.R_mo_314229_R1.H2 := by
  classical
  let A (i : Fin (g+2)) := (Finset.Icc 1 N).filter (fun k => f k = i)
  have data : ∀ i, ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A i, x k + wd k (r k) ≤ 2*(t i+1) ∧ y k + ht k (r k) ≤ 2*(t i+1)) ∧
      ∀ k ∈ A i, ∀ l ∈ A i, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k := fun i => pack i
  choose x y r hp using data
  refine ⟨N, g, f, t, (fun k => x (f k) k), (fun k => y (f k) k),
    (fun k => r (f k) k), area, ?_, ?_⟩
  · intro k hk
    exact (hp (f k)).1 k (Finset.mem_filter.mpr ⟨hk,rfl⟩)
  · intro k hk l hl different same
    have h := (hp (f k)).2 k (Finset.mem_filter.mpr ⟨hk,rfl⟩)
      l (Finset.mem_filter.mpr ⟨hl,same.symm⟩) different
    simpa only [← same] using h

private def halfSide (i : Fin 3) : ℕ := if i = 0 then 174 else if i = 1 then 140 else 187

namespace First

private def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
private def inventory : Finset ℕ := keys.toFinset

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
private theorem realized : FitsIn inventory 350 350 :=
  fits_of_rows keys 350 350 row (by decide +kernel) (by decide +kernel)

end First

namespace Square1

private def inventory : Finset ℕ := ([1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100] : List ℕ).toFinset

end Square1

namespace Choice1

private def residual : Finset ℕ := ([2, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 67, 69, 71, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset
private def assignment (k : ℕ) : Fin 3 :=
  if k ∈ First.inventory then 0 else if k ∈ Square1.inventory then 1 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem complete (middle : FitsIn Square1.inventory 282 282) (rest : FitsIn residual 376 376) : OMA.R_mo_314229_R1.H2 := by
  apply assemble (N := 100) (g := 1) assignment halfSide
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 0) = First.inventory := by decide +kernel
      rw [e]
      exact First.realized
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 1) = Square1.inventory := by decide +kernel
      rw [e]
      exact middle
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 2) = residual := by decide +kernel
      rw [e]
      exact rest

end Choice1

namespace Square2

private def inventory : Finset ℕ := ([1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100] : List ℕ).toFinset

end Square2

namespace Choice2

private def residual : Finset ℕ := ([3, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 68, 69, 70, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset
private def assignment (k : ℕ) : Fin 3 :=
  if k ∈ First.inventory then 0 else if k ∈ Square2.inventory then 1 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem complete (middle : FitsIn Square2.inventory 282 282) (rest : FitsIn residual 376 376) : OMA.R_mo_314229_R1.H2 := by
  apply assemble (N := 100) (g := 1) assignment halfSide
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 0) = First.inventory := by decide +kernel
      rw [e]
      exact First.realized
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 1) = Square2.inventory := by decide +kernel
      rw [e]
      exact middle
    · have e : (Finset.Icc 1 100).filter (fun k => assignment k = 2) = residual := by decide +kernel
      rw [e]
      exact rest

end Choice2

def H1 : Prop :=
  ∀ A ∈ ({([1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100] : List ℕ).toFinset,
      ([1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100] : List ℕ).toFinset} : Finset (Finset ℕ)),
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ 282 ∧ y k + ht k (r k) ≤ 282) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

def H2 : Prop :=
  ∃ A ∈ ({([2, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 67, 69, 71, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset,
      ([3, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 68, 69, 70, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset} : Finset (Finset ℕ)),
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ 376 ∧ y k + ht k (r k) ≤ 376) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → OMA.R_mo_314229_R1.H2 := by
  intro middle chosen
  obtain ⟨A, member, rest⟩ := chosen
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact Choice1.complete (middle _ (by decide +kernel)) rest
  · exact Choice2.complete (middle _ (by decide +kernel)) rest
end

end OMA.R_mo_314229_R1_H2_R2
