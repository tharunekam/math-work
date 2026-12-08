import Interpolation
import Midpoint

namespace W9061605Half
open scoped BigOperators

abbrev V := Fin 11
abbrev I := Fin 7
abbrev Point := V → ℕ
abbrev Cell := I → ℕ

def ticks : ℕ := 23040

def neighbors : V → ℕ := ![594,165,330,660,297,1042,1029,1034,1044,1033,992]
def rel (i j : V) : Prop := (neighbors i).testBit j.val = true
instance : DecidableRel rel := fun i j => inferInstanceAs (Decidable ((neighbors i).testBit j.val = true))

def digit (p : ℕ) (x : V) : ℕ := (p >>> (16*x.val)) % 65536
noncomputable def value (p : ℕ) (x : V) : ℝ := (digit p x : ℝ)/23040

def cost (a b : ℕ) : ℕ := ∑ i : V, ∑ j : V, if rel i j then digit a i * digit b j else 0

theorem scaled_edge (a b : ℕ) : W160Interpolation.edge rel (value a) (value b) = (cost a b : ℝ) / 23040^2 := by
  unfold W160Interpolation.edge cost
  push_cast
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : rel i j <;> simp [h, value] <;> ring

noncomputable def Good (c : Cell) : Prop := ∀ (w : V → ℝ), W160Subdivision.Covers (fun i => value (c i)) w →
  ∃ h : V → ℝ, (∀ v, 0 ≤ h v ∧ h v ≤ w v) ∧ (∑ v, h v) = 1/2 ∧ W160Interpolation.edge rel h h ≤ 1/25

def LeafTest (c pick : Cell) : Prop :=
  (∀ (i : I) (x : V), digit (pick i) x ≤ digit (c i) x) ∧
  (∀ i : I, (∑ x : V, digit (pick i) x) = 11520) ∧
  (∀ i j : I, 25 * cost (pick i) (pick j) ≤ ticks*ticks)
instance (c pick : Cell) : Decidable (LeafTest c pick) := by unfold LeafTest; infer_instance

theorem leaf_sound (c pick : Cell) (ok : LeafTest c pick) : Good c := by
  intro w hcov
  obtain ⟨a,ha,hsum,hpoint⟩ := hcov
  obtain ⟨h,hcap,hm,he⟩ := W160Interpolation.simplex_half (P := Unit) rel (fun i => value (c i))
      (fun _ i => value (pick i)) a ha hsum (fun _ => 1) (fun _ => zero_lt_one) (by simp)
      (by
        intro _ i x
        unfold value
        constructor
        · positivity
        · exact div_le_div_of_nonneg_right (by exact_mod_cast ok.1 i x) (by norm_num))
      (by
        intro _ i
        have hs : (∑ x : V, (digit (pick i) x : ℝ)) = 11520 := by exact_mod_cast ok.2.1 i
        simp only [value, ← Finset.sum_div, hs]
        norm_num)
      (by
        intro i j
        have hc : 25 * (cost (pick i) (pick j) : ℝ) ≤ 23040 * 23040 := by
          exact_mod_cast (show 25 * cost (pick i) (pick j) ≤ 23040 * 23040 from ok.2.2 i j)
        simp [scaled_edge]
        linarith)
  refine ⟨h, fun x => ⟨(hcap x).1, ?_⟩, hm, he⟩
  rw [← hpoint x]
  exact (hcap x).2

/-- The midpoint bit pattern names the actual arithmetic mean on every coordinate. -/
def MidTest (a b m : ℕ) : Prop := ∀ x : V, 2*digit m x = digit a x + digit b x
instance (a b m : ℕ) : Decidable (MidTest a b m) := by unfold MidTest; infer_instance

def changePoint (c : Cell) (i : I) (m : ℕ) (k : I) := if k = i then m else c k

theorem decode_child (c : Cell) (i j : I) (m : ℕ) (ok : MidTest (c i) (c j) m) :
    (fun k => value (changePoint c i m k)) = W160Subdivision.replaceEndpoint (fun k => value (c k)) i j := by
  funext k x
  by_cases h : k = i
  · subst k
    have hh : 2*(digit m x : ℝ) = digit (c i) x + digit (c j) x := by exact_mod_cast ok x
    simp only [changePoint, if_pos, value, W160Subdivision.replaceEndpoint]
    linarith
  · simp [changePoint, W160Subdivision.replaceEndpoint, h]

theorem fork_sound (c : Cell) (i j : I) (m : ℕ) (neq : i ≠ j) (ok : MidTest (c i) (c j) m)
    (left : Good (changePoint c j m)) (right : Good (changePoint c i m)) : Good c := by
  intro w h
  rcases W160Subdivision.midpoint_covers (fun k => value (c k)) w i j neq h with h1 | h2
  · apply right w
    rw [decode_child c i j m ok]
    exact h1
  · apply left w
    have rev : MidTest (c j) (c i) m := fun x => by simpa only [add_comm] using ok x
    rw [decode_child c j i m rev]
    exact h2

inductive Tree where
  | leaf (pick : Cell)
  | fork (i j : I) (mid : ℕ) (left right : Tree)

def namedLeaf (bank : Array ℕ) (code : ℕ) : Tree :=
  .leaf fun i => bank[(code >>> (16*i.val)) % 65536]!

def check (c : Cell) : Tree → Bool
  | .leaf pick => decide (LeafTest c pick)
  | .fork i j m l r => decide (i ≠ j) && (decide (MidTest (c i) (c j) m) &&
      (check (changePoint c j m) l && check (changePoint c i m) r))

theorem check_sound (c : Cell) (t : Tree) (ok : check c t = true) : Good c := by
  induction t generalizing c with
  | leaf pick => exact leaf_sound c pick (of_decide_eq_true ok)
  | fork i j m l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork_sound c i j m ok.1 ok.2.1 (il _ ok.2.2.1) (ir _ ok.2.2.2)

end W9061605Half
