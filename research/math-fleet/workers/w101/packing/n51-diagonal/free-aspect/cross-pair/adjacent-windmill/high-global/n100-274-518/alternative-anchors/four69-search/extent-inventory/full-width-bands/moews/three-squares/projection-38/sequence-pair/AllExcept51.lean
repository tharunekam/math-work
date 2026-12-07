import OMAReductions.R_mo_314229_R1

/-! Integral partial three-square coordinate certificate. -/
namespace W101.ThreeBoardWitness
open OMA.S_mo_314229

private structure Piece where
  group : Fin 3
  x : ℕ
  y : ℕ
  upright : Bool

private def piece : ℕ → Piece
  | 1 => ⟨1, 77, 80, false⟩
  | 2 => ⟨1, 72, 211, true⟩
  | 3 => ⟨2, 283, 80, false⟩
  | 4 => ⟨1, 272, 277, true⟩
  | 5 => ⟨1, 276, 277, false⟩
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 8 => ⟨2, 162, 204, false⟩
  | 9 => ⟨2, 283, 33, true⟩
  | 10 => ⟨1, 272, 266, true⟩
  | 11 => ⟨0, 254, 97, true⟩
  | 12 => ⟨0, 61, 288, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 14 => ⟨1, 74, 136, false⟩
  | 15 => ⟨1, 240, 266, true⟩
  | 16 => ⟨1, 255, 266, false⟩
  | 17 => ⟨2, 287, 80, true⟩
  | 18 => ⟨0, 192, 90, true⟩
  | 19 => ⟨1, 79, 61, true⟩
  | 20 => ⟨1, 77, 81, false⟩
  | 21 => ⟨1, 55, 80, false⟩
  | 22 => ⟨2, 292, 33, false⟩
  | 23 => ⟨0, 187, 66, true⟩
  | 24 => ⟨2, 283, 55, true⟩
  | 25 => ⟨2, 64, 220, false⟩
  | 26 => ⟨2, 37, 183, true⟩
  | 27 => ⟨0, 46, 261, false⟩
  | 28 => ⟨1, 224, 153, true⟩
  | 29 => ⟨1, 252, 153, false⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 32 => ⟨2, 64, 245, true⟩
  | 33 => ⟨2, 283, 0, false⟩
  | 34 => ⟨1, 55, 101, true⟩
  | 35 => ⟨2, 173, 341, false⟩
  | 36 => ⟨2, 0, 183, false⟩
  | 37 => ⟨2, 64, 183, false⟩
  | 38 => ⟨0, 74, 261, true⟩
  | 39 => ⟨2, 173, 302, false⟩
  | 40 => ⟨1, 98, 61, false⟩
  | 41 => ⟨1, 240, 182, false⟩
  | 42 => ⟨1, 240, 223, true⟩
  | 43 => ⟨0, 210, 66, false⟩
  | 44 => ⟨2, 174, 204, false⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 47 => ⟨1, 234, 0, false⟩
  | 48 => ⟨1, 234, 47, true⟩
  | 49 => ⟨1, 89, 101, false⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 52 => ⟨2, 162, 152, false⟩
  | 53 => ⟨2, 162, 99, false⟩
  | 54 => ⟨2, 174, 248, false⟩
  | 55 => ⟨1, 0, 80, true⟩
  | 56 => ⟨2, 317, 0, false⟩
  | 57 => ⟨1, 224, 96, false⟩
  | 58 => ⟨2, 229, 245, false⟩
  | 59 => ⟨2, 102, 161, false⟩
  | 60 => ⟨1, 79, 0, true⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 63 => ⟨2, 0, 219, false⟩
  | 64 => ⟨1, 74, 150, false⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, false⟩
  | 67 => ⟨1, 72, 214, true⟩
  | 68 => ⟨2, 307, 56, false⟩
  | 69 => ⟨2, 93, 91, true⟩
  | 70 => ⟨2, 219, 175, false⟩
  | 71 => ⟨1, 0, 211, false⟩
  | 72 => ⟨0, 192, 109, false⟩
  | 73 => ⟨2, 213, 303, false⟩
  | 74 => ⟨1, 0, 136, true⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 76 => ⟨2, 216, 99, false⟩
  | 77 => ⟨2, 95, 299, false⟩
  | 78 => ⟨2, 96, 220, true⟩
  | 79 => ⟨1, 0, 0, true⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 82 => ⟨2, 293, 124, false⟩
  | 83 => ⟨2, 290, 206, false⟩
  | 84 => ⟨0, 265, 97, false⟩
  | 85 => ⟨1, 139, 96, true⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 87 => ⟨2, 288, 289, false⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 90 => ⟨2, 93, 0, true⟩
  | 91 => ⟨2, 0, 92, false⟩
  | 92 => ⟨2, 0, 0, false⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 94 => ⟨2, 0, 282, false⟩
  | 95 => ⟨1, 139, 0, true⟩
  | 96 => ⟨0, 254, 0, true⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | 99 => ⟨2, 183, 0, false⟩
  | 100 => ⟨1, 139, 182, false⟩
  | _ => ⟨0, 0, 0, true⟩

private def half (i : Fin 3) : ℕ :=
  if i = 0 then 174 else if i = 1 then 140 else 187

def side (i : Fin 3) : ℕ := 2 * (half i + 1)

private def keys : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100]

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
    (∀ i, (∑ k ∈ keys.filter (fun k => f k = i), k*(k+1))
      + (if i = 2 then absent*(absent+1) else 0) = side i * side i) ∧
    (∀ k ∈ keys, x k + wd k (r k) ≤ side (f k) ∧ y k + ht k (r k) ≤ side (f k)) ∧
    (∀ k ∈ keys, ∀ l ∈ keys, k ≠ l → f k = f l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem all_except_51 : PartialSquarePacking 51 := by
  refine ⟨fun k => (piece k).group, fun k => (piece k).x,
    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro k hk
    have eq : keys.toFinset = ((Finset.Icc 1 100).erase 51) := by decide +kernel
    have mem : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)
    have hv : keys.all bounded = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hv k mem)
  · intro k hk l hl ne same
    have eq : keys.toFinset = ((Finset.Icc 1 100).erase 51) := by decide +kernel
    have mk : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)
    have ml : l ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hl)
    have hv : keys.all (fun a => keys.all (separate a)) = true := by decide +kernel
    have h := List.all_eq_true.mp (List.all_eq_true.mp hv k mk) l ml
    unfold separate at h
    exact ((of_decide_eq_true h).resolve_left ne).resolve_left (fun e => e same)

#print axioms all_except_51

end W101.ThreeBoardWitness
