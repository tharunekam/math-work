/- SPDX-License-Identifier: Apache-2.0 -/
import W19WagnerTemplates
import Mathlib.Tactic.FinCases

namespace W19WagnerExclusivity
open W19WagnerTemplates

/-- Exhaust the 8^6 tuples, retaining those whose 15 adjacency entries agree with a six-cycle. -/
private def «matches» (a b c d e f : Fin 8) : Bool :=
  decide (wagner.Adj a b) && decide (wagner.Adj b c) && decide (wagner.Adj c d) &&
  decide (wagner.Adj d e) && decide (wagner.Adj e f) && decide (wagner.Adj a f) &&
  !decide (wagner.Adj a c) && !decide (wagner.Adj a d) && !decide (wagner.Adj a e) &&
  !decide (wagner.Adj b d) && !decide (wagner.Adj b e) && !decide (wagner.Adj b f) &&
  !decide (wagner.Adj c e) && !decide (wagner.Adj c f) && !decide (wagner.Adj d f)

private def neighbors (a : Fin 8) := [a+1,a-1,a+4]
private theorem to_mem (a b : Fin 8) (h : wagner.Adj a b) : b∈neighbors a := by
  have all : ∀ a b : Fin 8, wagner.Adj a b → b∈neighbors a := by decide
  exact all a b h

private def rowOK (a : Fin 8) : Bool :=
  (neighbors a).all fun b => (neighbors b).all fun c => (neighbors c).all fun d =>
    (neighbors d).all fun e => (neighbors e).all fun f => !«matches» a b c d e f

private theorem bounded : ∀ a : Fin 8,rowOK a=true := by decide

private theorem noWalk (a b c d e f : Fin 8)
    (ab : wagner.Adj a b) (bc : wagner.Adj b c) (cd : wagner.Adj c d)
    (de : wagner.Adj d e) (ef : wagner.Adj e f) : «matches» a b c d e f=false := by
  have funB := List.all_eq_true.mp (bounded a) b (to_mem a b ab)
  have funC := List.all_eq_true.mp funB c (to_mem b c bc)
  have funD := List.all_eq_true.mp funC d (to_mem c d cd)
  have funE := List.all_eq_true.mp funD e (to_mem d e de)
  simpa using List.all_eq_true.mp funE f (to_mem e f ef)

theorem no_induced_hexagon : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g wagner) := by
  rintro ⟨f⟩
  have yes (i j : Fin 6) (h : (SimpleGraph.cycleGraph 6).Adj i j) : wagner.Adj (f i) (f j) :=
    f.map_rel_iff.mpr h
  have no (i j : Fin 6) (h : ¬(SimpleGraph.cycleGraph 6).Adj i j) : ¬wagner.Adj (f i) (f j) :=
    mt f.map_rel_iff.mp h
  have good : «matches» (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)=true := by
    simp only [«matches»,yes 0 1 (by decide),yes 1 2 (by decide),yes 2 3 (by decide),
      yes 3 4 (by decide),yes 4 5 (by decide),yes 0 5 (by decide),
      no 0 2 (by decide),no 0 3 (by decide),no 0 4 (by decide),no 1 3 (by decide),
      no 1 4 (by decide),no 1 5 (by decide),no 2 4 (by decide),no 2 5 (by decide),no 3 5 (by decide),
      decide_true,decide_false,Bool.not_false,Bool.true_and]
  have bad := noWalk _ _ _ _ _ _ (yes 0 1 (by decide)) (yes 1 2 (by decide))
    (yes 2 3 (by decide)) (yes 3 4 (by decide)) (yes 4 5 (by decide))
  rw [bad] at good
  contradiction

theorem exact (p q : Bool) : Nonempty ((SimpleGraph.cycleGraph 6) ↪g model p q) ↔
    p=false ∨ q=false := by
  cases p <;> cases q
  · exact iff_of_true ⟨embed15 false⟩ (Or.inl rfl)
  · exact iff_of_true ⟨embed15 true⟩ (Or.inl rfl)
  · exact iff_of_true ⟨embed37 true⟩ (Or.inr rfl)
  · rw [full]
    exact iff_of_false no_induced_hexagon (by decide)

end W19WagnerExclusivity
