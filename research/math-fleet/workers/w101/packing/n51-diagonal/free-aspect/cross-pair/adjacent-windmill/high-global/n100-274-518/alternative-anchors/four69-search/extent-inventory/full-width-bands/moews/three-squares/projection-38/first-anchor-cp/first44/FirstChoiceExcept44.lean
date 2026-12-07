import OMAReductions.R_mo_314229_R1

/-! Integral partial three-square coordinate certificate. -/
namespace W101.FirstChoiceExcept44
open OMA.S_mo_314229

private structure Piece where
  group : Fin 3
  x : ℕ
  y : ℕ
  upright : Bool

private def piece : ℕ → Piece
  | 1 => ⟨1, 77, 80, false⟩
  | 2 => ⟨2, 57, 228, false⟩
  | 3 => ⟨1, 70, 211, false⟩
  | 4 => ⟨1, 272, 277, true⟩
  | 5 => ⟨1, 276, 277, false⟩
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 8 => ⟨2, 57, 220, false⟩
  | 9 => ⟨2, 66, 220, true⟩
  | 10 => ⟨1, 272, 266, true⟩
  | 11 => ⟨0, 254, 97, true⟩
  | 12 => ⟨0, 61, 288, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 14 => ⟨1, 74, 136, false⟩
  | 15 => ⟨1, 240, 266, true⟩
  | 16 => ⟨1, 255, 266, false⟩
  | 17 => ⟨2, 170, 264, false⟩
  | 18 => ⟨0, 192, 90, true⟩
  | 19 => ⟨1, 79, 61, true⟩
  | 20 => ⟨1, 77, 81, false⟩
  | 21 => ⟨1, 55, 80, false⟩
  | 22 => ⟨2, 281, 52, false⟩
  | 23 => ⟨0, 187, 66, true⟩
  | 24 => ⟨2, 281, 74, true⟩
  | 25 => ⟨2, 281, 0, false⟩
  | 26 => ⟨2, 281, 25, true⟩
  | 27 => ⟨0, 46, 261, false⟩
  | 28 => ⟨1, 224, 153, true⟩
  | 29 => ⟨1, 252, 153, false⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 32 => ⟨2, 187, 334, true⟩
  | 33 => ⟨2, 187, 300, true⟩
  | 34 => ⟨1, 55, 101, true⟩
  | 35 => ⟨2, 188, 264, true⟩
  | 36 => ⟨2, 134, 180, true⟩
  | 37 => ⟨2, 96, 180, false⟩
  | 38 => ⟨0, 74, 261, true⟩
  | 39 => ⟨2, 57, 180, true⟩
  | 40 => ⟨1, 98, 61, false⟩
  | 41 => ⟨1, 240, 182, false⟩
  | 42 => ⟨1, 240, 223, true⟩
  | 43 => ⟨0, 210, 66, false⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 47 => ⟨1, 234, 0, false⟩
  | 48 => ⟨1, 234, 47, true⟩
  | 49 => ⟨1, 89, 101, false⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 51 => ⟨2, 55, 230, false⟩
  | 52 => ⟨2, 171, 157, true⟩
  | 53 => ⟨2, 170, 210, true⟩
  | 54 => ⟨2, 0, 230, false⟩
  | 55 => ⟨1, 0, 80, true⟩
  | 56 => ⟨2, 0, 174, false⟩
  | 57 => ⟨1, 224, 96, false⟩
  | 58 => ⟨2, 171, 99, false⟩
  | 59 => ⟨2, 230, 99, false⟩
  | 60 => ⟨1, 79, 0, true⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 63 => ⟨2, 107, 217, true⟩
  | 64 => ⟨1, 74, 150, false⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, false⟩
  | 67 => ⟨2, 307, 0, false⟩
  | 68 => ⟨1, 70, 214, false⟩
  | 69 => ⟨2, 223, 158, false⟩
  | 70 => ⟨1, 0, 211, true⟩
  | 71 => ⟨2, 305, 67, true⟩
  | 72 => ⟨0, 192, 109, false⟩
  | 73 => ⟨2, 223, 227, false⟩
  | 74 => ⟨1, 0, 136, true⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 76 => ⟨2, 220, 300, false⟩
  | 77 => ⟨2, 297, 221, false⟩
  | 78 => ⟨2, 297, 298, false⟩
  | 79 => ⟨1, 0, 0, true⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 82 => ⟨2, 293, 139, false⟩
  | 83 => ⟨2, 0, 91, false⟩
  | 84 => ⟨0, 265, 97, false⟩
  | 85 => ⟨1, 139, 96, true⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 87 => ⟨2, 84, 92, true⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 90 => ⟨2, 0, 0, true⟩
  | 91 => ⟨2, 90, 0, true⟩
  | 92 => ⟨2, 0, 284, false⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 94 => ⟨2, 93, 281, true⟩
  | 95 => ⟨1, 139, 0, true⟩
  | 96 => ⟨0, 254, 0, true⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | 99 => ⟨2, 181, 0, false⟩
  | 100 => ⟨1, 139, 182, false⟩
  | _ => ⟨0, 0, 0, true⟩

private def half (i : Fin 3) : ℕ :=
  if i = 0 then 174 else if i = 1 then 140 else 187

def side (i : Fin 3) : ℕ := 2 * (half i + 1)

private def keys : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100]

private def bounded (k : ℕ) : Bool :=
  decide ((piece k).x + wd k (piece k).upright ≤ side (piece k).group ∧
    (piece k).y + ht k (piece k).upright ≤ side (piece k).group)

private def separate (k l : ℕ) : Bool :=
  decide (k = l ∨ (piece k).group ≠ (piece l).group ∨
    (piece k).x + wd k (piece k).upright ≤ (piece l).x ∨
    (piece l).x + wd l (piece l).upright ≤ (piece k).x ∨
    (piece k).y + ht k (piece k).upright ≤ (piece l).y ∨
    (piece l).y + ht l (piece l).upright ≤ (piece k).y)

def PartialSquarePacking (absent : ℕ) : Prop :=
  ∃ (f : ℕ → Fin 3) (x y : ℕ → ℕ) (r : ℕ → Bool),
    let keys := (Finset.Icc 1 100).erase absent
    (keys.filter (fun k => f k = 0) = {6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98} ∧
     keys.filter (fun k => f k = 1) = {1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100}) ∧
    (∀ i, (∑ k ∈ keys.filter (fun k => f k = i), k*(k+1))
      + (if i = 2 then absent*(absent+1) else 0) = side i * side i) ∧
    (∀ k ∈ keys, x k + wd k (r k) ≤ side (f k) ∧ y k + ht k (r k) ≤ side (f k)) ∧
    (∀ k ∈ keys, ∀ l ∈ keys, k ≠ l → f k = f l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem all_except_44 : PartialSquarePacking 44 := by
  refine ⟨fun k => (piece k).group, fun k => (piece k).x,
    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_, ?_⟩
  · constructor <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro k hk
    have eq : keys.toFinset = ((Finset.Icc 1 100).erase 44) := by decide +kernel
    have mem : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)
    have hv : keys.all bounded = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hv k mem)
  · intro k hk l hl ne same
    have eq : keys.toFinset = ((Finset.Icc 1 100).erase 44) := by decide +kernel
    have mk : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)
    have ml : l ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hl)
    have hv : keys.all (fun a => keys.all (separate a)) = true := by decide +kernel
    have h := List.all_eq_true.mp (List.all_eq_true.mp hv k mk) l ml
    unfold separate at h
    exact ((of_decide_eq_true h).resolve_left ne).resolve_left (fun e => e same)

#print axioms all_except_44

end W101.FirstChoiceExcept44
