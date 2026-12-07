import Bridge
import Resolution

namespace Fleet107
open OMA.E107FiniteBridge

private inductive Entry where
  | unused
  | turn (a b c : Point)
  | flag (a d : Point)
  deriving DecidableEq

private def entries : Array Entry := #[
  .unused, .turn 0 1 2, .turn 0 1 3, .turn 0 1 4, .turn 0 1 5, .turn 0 1 6, .turn 0 1 7,
  .turn 0 1 8, .turn 0 1 9, .turn 0 1 10, .turn 0 1 11, .turn 0 1 12, .turn 0 1 13, .turn 0 1 14,
  .turn 0 2 3, .turn 0 2 4, .turn 0 2 5, .turn 0 2 6, .turn 0 2 7, .turn 0 2 8, .turn 0 2 9,
  .turn 0 2 10, .turn 0 2 11, .turn 0 2 12, .turn 0 2 13, .turn 0 2 14, .turn 0 3 4, .turn 0 3 5,
  .turn 0 3 6, .turn 0 3 7, .turn 0 3 8, .turn 0 3 9, .turn 0 3 10, .turn 0 3 11, .turn 0 3 12,
  .turn 0 3 13, .turn 0 3 14, .turn 0 4 5, .turn 0 4 6, .turn 0 4 7, .turn 0 4 8, .turn 0 4 9,
  .turn 0 4 10, .turn 0 4 11, .turn 0 4 12, .turn 0 4 13, .turn 0 4 14, .turn 0 5 6, .turn 0 5 7,
  .turn 0 5 8, .turn 0 5 9, .turn 0 5 10, .turn 0 5 11, .turn 0 5 12, .turn 0 5 13, .turn 0 5 14,
  .turn 0 6 7, .turn 0 6 8, .turn 0 6 9, .turn 0 6 10, .turn 0 6 11, .turn 0 6 12, .turn 0 6 13,
  .turn 0 6 14, .turn 0 7 8, .turn 0 7 9, .turn 0 7 10, .turn 0 7 11, .turn 0 7 12, .turn 0 7 13,
  .turn 0 7 14, .turn 0 8 9, .turn 0 8 10, .turn 0 8 11, .turn 0 8 12, .turn 0 8 13, .turn 0 8 14,
  .turn 0 9 10, .turn 0 9 11, .turn 0 9 12, .turn 0 9 13, .turn 0 9 14, .turn 0 10 11, .turn 0 10 12,
  .turn 0 10 13, .turn 0 10 14, .turn 0 11 12, .turn 0 11 13, .turn 0 11 14, .turn 0 12 13, .turn 0 12 14,
  .turn 0 13 14, .turn 1 2 3, .turn 1 2 4, .turn 1 2 5, .turn 1 2 6, .turn 1 2 7, .turn 1 2 8,
  .turn 1 2 9, .turn 1 2 10, .turn 1 2 11, .turn 1 2 12, .turn 1 2 13, .turn 1 2 14, .turn 1 3 4,
  .turn 1 3 5, .turn 1 3 6, .turn 1 3 7, .turn 1 3 8, .turn 1 3 9, .turn 1 3 10, .turn 1 3 11,
  .turn 1 3 12, .turn 1 3 13, .turn 1 3 14, .turn 1 4 5, .turn 1 4 6, .turn 1 4 7, .turn 1 4 8,
  .turn 1 4 9, .turn 1 4 10, .turn 1 4 11, .turn 1 4 12, .turn 1 4 13, .turn 1 4 14, .turn 1 5 6,
  .turn 1 5 7, .turn 1 5 8, .turn 1 5 9, .turn 1 5 10, .turn 1 5 11, .turn 1 5 12, .turn 1 5 13,
  .turn 1 5 14, .turn 1 6 7, .turn 1 6 8, .turn 1 6 9, .turn 1 6 10, .turn 1 6 11, .turn 1 6 12,
  .turn 1 6 13, .turn 1 6 14, .turn 1 7 8, .turn 1 7 9, .turn 1 7 10, .turn 1 7 11, .turn 1 7 12,
  .turn 1 7 13, .turn 1 7 14, .turn 1 8 9, .turn 1 8 10, .turn 1 8 11, .turn 1 8 12, .turn 1 8 13,
  .turn 1 8 14, .turn 1 9 10, .turn 1 9 11, .turn 1 9 12, .turn 1 9 13, .turn 1 9 14, .turn 1 10 11,
  .turn 1 10 12, .turn 1 10 13, .turn 1 10 14, .turn 1 11 12, .turn 1 11 13, .turn 1 11 14, .turn 1 12 13,
  .turn 1 12 14, .turn 1 13 14, .turn 2 3 4, .turn 2 3 5, .turn 2 3 6, .turn 2 3 7, .turn 2 3 8,
  .turn 2 3 9, .turn 2 3 10, .turn 2 3 11, .turn 2 3 12, .turn 2 3 13, .turn 2 3 14, .turn 2 4 5,
  .turn 2 4 6, .turn 2 4 7, .turn 2 4 8, .turn 2 4 9, .turn 2 4 10, .turn 2 4 11, .turn 2 4 12,
  .turn 2 4 13, .turn 2 4 14, .turn 2 5 6, .turn 2 5 7, .turn 2 5 8, .turn 2 5 9, .turn 2 5 10,
  .turn 2 5 11, .turn 2 5 12, .turn 2 5 13, .turn 2 5 14, .turn 2 6 7, .turn 2 6 8, .turn 2 6 9,
  .turn 2 6 10, .turn 2 6 11, .turn 2 6 12, .turn 2 6 13, .turn 2 6 14, .turn 2 7 8, .turn 2 7 9,
  .turn 2 7 10, .turn 2 7 11, .turn 2 7 12, .turn 2 7 13, .turn 2 7 14, .turn 2 8 9, .turn 2 8 10,
  .turn 2 8 11, .turn 2 8 12, .turn 2 8 13, .turn 2 8 14, .turn 2 9 10, .turn 2 9 11, .turn 2 9 12,
  .turn 2 9 13, .turn 2 9 14, .turn 2 10 11, .turn 2 10 12, .turn 2 10 13, .turn 2 10 14, .turn 2 11 12,
  .turn 2 11 13, .turn 2 11 14, .turn 2 12 13, .turn 2 12 14, .turn 2 13 14, .turn 3 4 5, .turn 3 4 6,
  .turn 3 4 7, .turn 3 4 8, .turn 3 4 9, .turn 3 4 10, .turn 3 4 11, .turn 3 4 12, .turn 3 4 13,
  .turn 3 4 14, .turn 3 5 6, .turn 3 5 7, .turn 3 5 8, .turn 3 5 9, .turn 3 5 10, .turn 3 5 11,
  .turn 3 5 12, .turn 3 5 13, .turn 3 5 14, .turn 3 6 7, .turn 3 6 8, .turn 3 6 9, .turn 3 6 10,
  .turn 3 6 11, .turn 3 6 12, .turn 3 6 13, .turn 3 6 14, .turn 3 7 8, .turn 3 7 9, .turn 3 7 10,
  .turn 3 7 11, .turn 3 7 12, .turn 3 7 13, .turn 3 7 14, .turn 3 8 9, .turn 3 8 10, .turn 3 8 11,
  .turn 3 8 12, .turn 3 8 13, .turn 3 8 14, .turn 3 9 10, .turn 3 9 11, .turn 3 9 12, .turn 3 9 13,
  .turn 3 9 14, .turn 3 10 11, .turn 3 10 12, .turn 3 10 13, .turn 3 10 14, .turn 3 11 12, .turn 3 11 13,
  .turn 3 11 14, .turn 3 12 13, .turn 3 12 14, .turn 3 13 14, .turn 4 5 6, .turn 4 5 7, .turn 4 5 8,
  .turn 4 5 9, .turn 4 5 10, .turn 4 5 11, .turn 4 5 12, .turn 4 5 13, .turn 4 5 14, .turn 4 6 7,
  .turn 4 6 8, .turn 4 6 9, .turn 4 6 10, .turn 4 6 11, .turn 4 6 12, .turn 4 6 13, .turn 4 6 14,
  .turn 4 7 8, .turn 4 7 9, .turn 4 7 10, .turn 4 7 11, .turn 4 7 12, .turn 4 7 13, .turn 4 7 14,
  .turn 4 8 9, .turn 4 8 10, .turn 4 8 11, .turn 4 8 12, .turn 4 8 13, .turn 4 8 14, .turn 4 9 10,
  .turn 4 9 11, .turn 4 9 12, .turn 4 9 13, .turn 4 9 14, .turn 4 10 11, .turn 4 10 12, .turn 4 10 13,
  .turn 4 10 14, .turn 4 11 12, .turn 4 11 13, .turn 4 11 14, .turn 4 12 13, .turn 4 12 14, .turn 4 13 14,
  .turn 5 6 7, .turn 5 6 8, .turn 5 6 9, .turn 5 6 10, .turn 5 6 11, .turn 5 6 12, .turn 5 6 13,
  .turn 5 6 14, .turn 5 7 8, .turn 5 7 9, .turn 5 7 10, .turn 5 7 11, .turn 5 7 12, .turn 5 7 13,
  .turn 5 7 14, .turn 5 8 9, .turn 5 8 10, .turn 5 8 11, .turn 5 8 12, .turn 5 8 13, .turn 5 8 14,
  .turn 5 9 10, .turn 5 9 11, .turn 5 9 12, .turn 5 9 13, .turn 5 9 14, .turn 5 10 11, .turn 5 10 12,
  .turn 5 10 13, .turn 5 10 14, .turn 5 11 12, .turn 5 11 13, .turn 5 11 14, .turn 5 12 13, .turn 5 12 14,
  .turn 5 13 14, .turn 6 7 8, .turn 6 7 9, .turn 6 7 10, .turn 6 7 11, .turn 6 7 12, .turn 6 7 13,
  .turn 6 7 14, .turn 6 8 9, .turn 6 8 10, .turn 6 8 11, .turn 6 8 12, .turn 6 8 13, .turn 6 8 14,
  .turn 6 9 10, .turn 6 9 11, .turn 6 9 12, .turn 6 9 13, .turn 6 9 14, .turn 6 10 11, .turn 6 10 12,
  .turn 6 10 13, .turn 6 10 14, .turn 6 11 12, .turn 6 11 13, .turn 6 11 14, .turn 6 12 13, .turn 6 12 14,
  .turn 6 13 14, .turn 7 8 9, .turn 7 8 10, .turn 7 8 11, .turn 7 8 12, .turn 7 8 13, .turn 7 8 14,
  .turn 7 9 10, .turn 7 9 11, .turn 7 9 12, .turn 7 9 13, .turn 7 9 14, .turn 7 10 11, .turn 7 10 12,
  .turn 7 10 13, .turn 7 10 14, .turn 7 11 12, .turn 7 11 13, .turn 7 11 14, .turn 7 12 13, .turn 7 12 14,
  .turn 7 13 14, .turn 8 9 10, .turn 8 9 11, .turn 8 9 12, .turn 8 9 13, .turn 8 9 14, .turn 8 10 11,
  .turn 8 10 12, .turn 8 10 13, .turn 8 10 14, .turn 8 11 12, .turn 8 11 13, .turn 8 11 14, .turn 8 12 13,
  .turn 8 12 14, .turn 8 13 14, .turn 9 10 11, .turn 9 10 12, .turn 9 10 13, .turn 9 10 14, .turn 9 11 12,
  .turn 9 11 13, .turn 9 11 14, .turn 9 12 13, .turn 9 12 14, .turn 9 13 14, .turn 10 11 12, .turn 10 11 13,
  .turn 10 11 14, .turn 10 12 13, .turn 10 12 14, .turn 10 13 14, .turn 11 12 13, .turn 11 12 14, .turn 11 13 14,
  .turn 12 13 14, .flag 0 3, .flag 0 4, .flag 0 5, .flag 0 6, .flag 0 7, .flag 0 8,
  .flag 0 9, .flag 0 10, .flag 0 11, .flag 0 12, .flag 0 13, .flag 0 14, .flag 1 4,
  .flag 1 5, .flag 1 6, .flag 1 7, .flag 1 8, .flag 1 9, .flag 1 10, .flag 1 11,
  .flag 1 12, .flag 1 13, .flag 1 14, .flag 2 5, .flag 2 6, .flag 2 7, .flag 2 8,
  .flag 2 9, .flag 2 10, .flag 2 11, .flag 2 12, .flag 2 13, .flag 2 14, .flag 3 6,
  .flag 3 7, .flag 3 8, .flag 3 9, .flag 3 10, .flag 3 11, .flag 3 12, .flag 3 13,
  .flag 3 14, .flag 4 7, .flag 4 8, .flag 4 9, .flag 4 10, .flag 4 11, .flag 4 12,
  .flag 4 13, .flag 4 14, .flag 5 8, .flag 5 9, .flag 5 10, .flag 5 11, .flag 5 12,
  .flag 5 13, .flag 5 14, .flag 6 9, .flag 6 10, .flag 6 11, .flag 6 12, .flag 6 13,
  .flag 6 14, .flag 7 10, .flag 7 11, .flag 7 12, .flag 7 13, .flag 7 14, .flag 8 11,
  .flag 8 12, .flag 8 13, .flag 8 14, .flag 9 12, .flag 9 13, .flag 9 14, .flag 10 13,
  .flag 10 14, .flag 11 14]

private def turnId (a b c : Point) : Nat :=
  let beforeA := 455 - (15-a.val)*(14-a.val)*(13-a.val)/6
  let beforeB := (14-a.val)*(13-a.val)/2 - (15-b.val)*(14-b.val)/2
  beforeA + beforeB + (c.val-b.val)

private def flagId (a d : Point) : Nat :=
  456 + (78 - (12-a.val)*(13-a.val)/2) + (d.val-a.val-3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem turn_lookup : ∀ a b c : Point, a < b → b < c →
    entries[turnId a b c]? = some (.turn a b c) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem flag_lookup : ∀ a d : Point, a.val + 3 ≤ d.val →
    entries[flagId a d]? = some (.flag a d) := by decide

private def assignment (h : Coloring) (u : Flags) (i : Nat) : Bool :=
  match entries[i]? with
  | some (.turn a b c) => h a b c
  | some (.flag a d) => u a d
  | _ => false

set_option maxRecDepth 10000 in
private theorem read_turn (h : Coloring) (u : Flags) {a b c : Point}
    (hab : a < b) (hbc : b < c) : assignment h u (turnId a b c) = h a b c := by
  unfold assignment
  rw [turn_lookup a b c hab hbc]

set_option maxRecDepth 10000 in
private theorem read_flag (h : Coloring) (u : Flags) {a d : Point}
    (had : a.val + 3 ≤ d.val) : assignment h u (flagId a d) = u a d := by
  unfold assignment
  rw [flag_lookup a d had]

private def literal (i : Nat) (s : Bool) : Clause :=
  if s then ⟨2^i, 0⟩ else ⟨0, 2^i⟩

private def unite (c d : Clause) : Clause := ⟨c.pos ||| d.pos, c.neg ||| d.neg⟩

private def three (i j k : Nat) (s t u : Bool) : Clause :=
  unite (literal i s) (unite (literal j t) (literal k u))

private theorem literal_holds {v : Nat → Bool} {i : Nat} {s : Bool} (hs : v i = s) :
    (literal i s).Holds v := by
  cases s with
  | false => exact ⟨i, Or.inr ⟨by simp [literal, Nat.testBit_two_pow], hs⟩⟩
  | true => exact ⟨i, Or.inl ⟨by simp [literal, Nat.testBit_two_pow], hs⟩⟩

private theorem unite_holds {v : Nat → Bool} {c d : Clause} (w : c.Holds v ∨ d.Holds v) :
    (unite c d).Holds v := by
  rcases w with ⟨i, h⟩ | ⟨i, h⟩
  · refine ⟨i, ?_⟩
    rcases h with ⟨p, t⟩ | ⟨n, f⟩
    · exact Or.inl ⟨by simp [unite, Nat.testBit_or, p], t⟩
    · exact Or.inr ⟨by simp [unite, Nat.testBit_or, n], f⟩
  · refine ⟨i, ?_⟩
    rcases h with ⟨p, t⟩ | ⟨n, f⟩
    · exact Or.inl ⟨by simp [unite, Nat.testBit_or, p], t⟩
    · exact Or.inr ⟨by simp [unite, Nat.testBit_or, n], f⟩

private theorem three_holds {v : Nat → Bool} {i j k : Nat} {s t u : Bool}
    (w : v i = s ∨ v j = t ∨ v k = u) : (three i j k s t u).Holds v := by
  rcases w with a | b | c
  · exact unite_holds (Or.inl (literal_holds a))
  · exact unite_holds (Or.inr (unite_holds (Or.inl (literal_holds b))))
  · exact unite_holds (Or.inr (unite_holds (Or.inr (literal_holds c))))

private def quadRows (a b c d : Point) : List Clause :=
  let i := turnId a b c
  let j := turnId a b d
  let k := turnId a c d
  let l := turnId b c d
  let g := flagId a d
  [three i j k true false true, three i j k false true false,
   three i j l true false true, three i j l false true false,
   three i k l true false true, three i k l false true false,
   three j k l true false true, three j k l false true false,
   three i l g false false true, three i l g true true false]

private def quintRows (a b c d e : Point) : List Clause :=
  let i := turnId a b c
  let j := turnId b c d
  let k := turnId c d e
  [three i j k true true true, three i j k false false false]

private theorem quad_rows_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {a b c d : Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {cl : Clause} (hc : cl ∈ quadRows a b c d) : cl.Holds (assignment h u) := by
  obtain ⟨p₁, p₂, p₃, p₄, f₁, f₂⟩ := H.quad hab hbc hcd
  have abc := read_turn h u hab hbc
  have abd := read_turn h u hab (lt_trans hbc hcd)
  have acd := read_turn h u (lt_trans hab hbc) hcd
  have bcd := read_turn h u hbc hcd
  have flag := read_flag h u (a := a) (d := d) (by
    change a.val < b.val at hab
    change b.val < c.val at hbc
    change c.val < d.val at hcd
    omega)
  simp only [quadRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply three_holds <;> simp only [abc, abd, acd, bcd, flag] <;>
    first | exact p₁.1 | exact p₁.2 | exact p₂.1 | exact p₂.2 |
      exact p₃.1 | exact p₃.2 | exact p₄.1 | exact p₄.2 | exact f₁ | exact f₂

private theorem quint_rows_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {a b c d e : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    {cl : Clause} (hc : cl ∈ quintRows a b c d e) : cl.Holds (assignment h u) := by
  have Q := H.quint hab hbc hcd hde
  have abc := read_turn h u hab hbc
  have bcd := read_turn h u hbc hcd
  have cde := read_turn h u hcd hde
  simp only [quintRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> apply three_holds <;> simp only [abc, bcd, cde] <;>
    first | exact Q.1 | exact Q.2

private def points := List.finRange 15

private def afterPoint (a : Point) : List Point := points.filter (fun b => decide (a < b))

private theorem increasing {a b : Point} (h : b ∈ afterPoint a) : a < b := by
  simpa [afterPoint] using (List.mem_filter.mp h).2

private def allQuads : List Clause :=
  points.flatMap fun a => (afterPoint a).flatMap fun b =>
    (afterPoint b).flatMap fun c => (afterPoint c).flatMap fun d => quadRows a b c d

private def allQuints : List Clause :=
  points.flatMap fun a => (afterPoint a).flatMap fun b => (afterPoint b).flatMap fun c =>
    (afterPoint c).flatMap fun d => (afterPoint d).flatMap fun e => quintRows a b c d e

private theorem all_quads_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {cl : Clause} (hc : cl ∈ allQuads) : cl.Holds (assignment h u) := by
  simp only [allQuads, List.mem_flatMap] at hc
  obtain ⟨a, _, b, hb, c, hc, d, hd, hcl⟩ := hc
  exact quad_rows_hold H (increasing hb) (increasing hc) (increasing hd) hcl

private theorem all_quints_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {cl : Clause} (hc : cl ∈ allQuints) : cl.Holds (assignment h u) := by
  simp only [allQuints, List.mem_flatMap] at hc
  obtain ⟨a, _, b, hb, c, hc, d, hd, e, he, hcl⟩ := hc
  exact quint_rows_hold H (increasing hb) (increasing hc) (increasing hd) (increasing he) hcl

def base : Array Clause :=
  (⟨1, 1⟩ :: ((allQuads ++ allQuints) ++ [literal 1 true])).toArray

theorem base_valid_of_constraints {h : Coloring} {u : Flags} (H : Constraints h u)
    (firstColor : h 0 1 2 = true) : ∃ v, Valid v base := by
  refine ⟨assignment h u, ?_⟩
  intro c hc
  simp only [base, List.mem_toArray, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | (hq | hq) | rfl
  · exact holds_taut _
  · exact all_quads_hold H hq
  · exact all_quints_hold H hq
  · apply literal_holds
    calc assignment h u 1 = h 0 1 2 := read_turn h u (a := 0) (b := 1) (c := 2) (by decide) (by decide)
         _ = true := firstColor

theorem target_of_invalid_base (refutation : ∀ v, Valid v base → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  apply target_of_normalized_unsat
  intro h u H hfirst
  obtain ⟨v, valid⟩ := base_valid_of_constraints H hfirst
  exact refutation v valid

end Fleet107
