import Std

namespace FourMatching

universe u v

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Cell := Nat × Nat

/-- The five equality patterns among three labels outside the core. -/
def exterior (shape : Fin 5) (color : Fin 3) : Nat :=
  match shape.val, color.val with
  | 0, _ => 4
  | 1, 2 => 5
  | 1, _ => 4
  | 2, 1 => 5
  | 2, _ => 4
  | 3, 0 => 4
  | 3, _ => 5
  | _, c => 4 + c

/-- The three colors after fixing one failed cell at the origin.
Indices 0 and 1 are the two edges deleted at that cell. -/
def edge (rows cols : Fin 5) (color : Fin 3) (index : Fin 5) : Cell :=
  match index.val with
  | 0 => (0, exterior cols color)
  | 1 => (exterior rows color, 0)
  | k + 2 => (k + 1, if color.val = 2 then 1 + (k + 1) % 3 else k + 1)

abbrev Apart {R : Type u} {C : Type v} (x y : R × C) := x.1 ≠ y.1 ∧ x.2 ≠ y.2

abbrev Extension {R : Type u} {C : Type v} (f : Fin 3 → Fin 5 → R × C) (x : R × C) :=
  ∃ i j k : Fin 5,
    Apart x (f 0 i) ∧ Apart x (f 1 j) ∧ Apart x (f 2 k) ∧
    Apart (f 0 i) (f 1 j) ∧ Apart (f 0 i) (f 2 k) ∧ Apart (f 1 j) (f 2 k)

abbrev cell (x : Fin 8 × Fin 8) : Cell := (x.1.val, x.2.val)

private def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

private def anyFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).any p

private theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  simp [allFin, List.all_eq_true, List.mem_finRange]

private theorem anyFin_eq_true {n : Nat} {p : Fin n → Bool} :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  simp [anyFin, List.any_eq_true, List.mem_finRange]

private def apartB (x y : Cell) : Bool := x.1 != y.1 && x.2 != y.2

private def extB (rows cols : Fin 5) (x : Cell) : Bool :=
  anyFin 5 fun i => anyFin 5 fun j => anyFin 5 fun k =>
    let a := edge rows cols 0 i
    let b := edge rows cols 1 j
    let c := edge rows cols 2 k
    apartB x a && apartB x b && apartB x c && apartB a b && apartB a c && apartB b c

private theorem extB_iff (rows cols : Fin 5) (x : Cell) :
    extB rows cols x = true ↔ Extension (edge rows cols) x := by
  simp [extB, anyFin_eq_true, apartB, Extension, Apart, and_assoc]

/-- Label 7 on either side stands for a vertex off all three matchings. -/
private theorem normalized_obstruction_bool :
    allFin 5 fun rows => allFin 5 fun cols => allFin 8 fun r => allFin 8 fun c =>
      (!extB rows cols (r.val, c.val)) ==
        ((r.val == 0 && c.val == 0) ||
         (rows.val == 0 && cols.val == 0 && r.val == 4 && c.val == 4)) := by
  decide

theorem normalized_obstruction :
    ∀ rows cols : Fin 5, ∀ r c : Fin 8,
      (¬ Extension (edge rows cols) (r.val, c.val)) ↔
        ((r.val, c.val) = ((0, 0) : Cell) ∨
         rows.val = 0 ∧ cols.val = 0 ∧ (r.val, c.val) = ((4, 4) : Cell)) := by
  intro rows cols r c
  have h := (allFin_eq_true.mp (allFin_eq_true.mp (allFin_eq_true.mp (allFin_eq_true.mp
    normalized_obstruction_bool rows) cols) r) c)
  rw [← extB_iff]
  cases he : extB rows cols (r.val, c.val) <;> simp [he, and_assoc] at h ⊢
  · exact h
  · constructor
    · intro hr hc; rcases h.1 with h1 | h2 <;> contradiction
    · intro hrow hcol hr hc
      rcases h.2 with ((h1 | h2) | h3) | h4 <;> contradiction

/-- At least one of three distinct candidate cells extends; they may share endpoints. -/
theorem one_of_three (rows cols : Fin 5) (x y z : Fin 8 × Fin 8)
    (hxy : cell x ≠ cell y) (hxz : cell x ≠ cell z) (hyz : cell y ≠ cell z) :
    Extension (edge rows cols) (cell x) ∨
    Extension (edge rows cols) (cell y) ∨ Extension (edge rows cols) (cell z) := by
  apply Classical.byContradiction
  intro bad
  have exc (v : Fin 8 × Fin 8) (hv : ¬ Extension (edge rows cols) (cell v)) :
      cell v = (0, 0) ∨ cell v = (4, 4) := by
    rcases (normalized_obstruction rows cols v.1 v.2).mp hv with first | second
    · exact Or.inl first
    · exact Or.inr second.2.2
  have ex := exc x (fun h => bad (Or.inl h))
  have ey := exc y (fun h => bad (Or.inr (Or.inl h)))
  have ez := exc z (fun h => bad (Or.inr (Or.inr h)))
  rcases ex with x0 | x4 <;> rcases ey with y0 | y4 <;> rcases ez with z0 | z4
  all_goals first
    | exact hxy (x0.trans y0.symm)
    | exact hxy (x4.trans y4.symm)
    | exact hxz (x0.trans z0.symm)
    | exact hxz (x4.trans z4.symm)
    | exact hyz (y0.trans z0.symm)
    | exact hyz (y4.trans z4.symm)

/-- Different encoded coordinates imply different original coordinates.
This transports a checked finite witness to arbitrary row and column labels. -/
theorem transport {R : Type u} {C : Type v} (rows cols : Fin 5)
    (actual : Fin 3 → Fin 5 → R × C) (rowCode : R → Nat) (colCode : C → Nat)
    (x : R × C) (r c : Fin 8)
    (hmap : ∀ color i, (rowCode (actual color i).1, colCode (actual color i).2) =
      edge rows cols color i)
    (hx : (rowCode x.1, colCode x.2) = (r.val, c.val))
    (good : ¬ ((r.val, c.val) = ((0, 0) : Cell) ∨
      rows.val = 0 ∧ cols.val = 0 ∧ (r.val, c.val) = ((4, 4) : Cell))) :
    Extension actual x := by
  classical
  have extn : Extension (edge rows cols) (r.val, c.val) := by
    apply Classical.byContradiction
    intro h
    exact good ((normalized_obstruction rows cols r c).mp h)
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := extn
  let code (u : R × C) : Cell := (rowCode u.1, colCode u.2)
  have lift (u v : R × C) (h : Apart (code u) (code v)) : Apart u v :=
    ⟨fun eq => h.1 (congrArg rowCode eq), fun eq => h.2 (congrArg colCode eq)⟩
  have codedEdge (color : Fin 3) (index : Fin 5) :
      code (actual color index) = edge rows cols color index := hmap color index
  have codedX : code x = (r.val, c.val) := hx
  refine ⟨i, j, k, lift x (actual 0 i) ?_, lift x (actual 1 j) ?_,
    lift x (actual 2 k) ?_, lift (actual 0 i) (actual 1 j) ?_,
    lift (actual 0 i) (actual 2 k) ?_, lift (actual 1 j) (actual 2 k) ?_⟩
  · simpa only [codedX, codedEdge] using hi
  · simpa only [codedX, codedEdge] using hj
  · simpa only [codedX, codedEdge] using hk
  · simpa only [codedEdge] using hij
  · simpa only [codedEdge] using hik
  · simpa only [codedEdge] using hjk

#print axioms normalized_obstruction
#print axioms one_of_three
#print axioms transport

end FourMatching
