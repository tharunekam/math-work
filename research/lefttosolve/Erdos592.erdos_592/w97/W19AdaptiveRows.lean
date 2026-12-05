/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/-! A finite-stage scheduling lemma for a sequence of rows whose indices
are chosen during construction. Each stage opens one row, then visits one
cell requested in a row that is already open. -/
namespace W97AdaptiveRows
universe u

/-- Each choice consults a finite history. A new row accepts earlier points;
a new point avoids earlier neighbors and is good into every currently open
row. In applications goodness into its own row follows from independence. -/
structure Rules (X : Type u) (Cell : Nat → Nat → X → Prop)
    (Edge : X → X → Prop) (Good : X → Nat → Prop) : Prop where
  fresh : ∀ {n : Nat} (rows : Fin n → Nat) (past : Fin n → X), ∃ j : Nat,
    (∀ i, rows i < j) ∧ (∀ i, Good (past i) j)
  pick : ∀ {n : Nat} (j c : Nat) (past : Fin n → X) (rows : Fin (n+1) → Nat),
    (∀ i, Good (past i) j) →
    ∃ x, Cell j c x ∧ (∀ i, ¬ Edge (past i) x) ∧ (∀ i, Good x (rows i))

private structure Stage (X : Type u) (Good : X → Nat → Prop) (n : Nat) where
  row : Nat → Nat
  pt : Nat → X
  good : ∀ i j, i < n → j < n → Good (pt i) (row j)

private def appendAt {T : Type u} (f : Nat → T) (n : Nat) (a : T) (k : Nat) : T :=
  if k = n then a else f k

private theorem advance {X : Type u} {Cell Edge Good}
    (rules : Rules X Cell Edge Good) {n : Nat} (s : Stage X Good n)
    (i c : Nat) (onTime : i ≤ n) :
    ∃ t : Stage X Good (n+1),
      (∀ k, k < n → t.row k = s.row k ∧ t.pt k = s.pt k) ∧
      (∀ k, k < n → s.row k < t.row n) ∧
      Cell (t.row i) c (t.pt n) ∧ (∀ k, k < n → ¬ Edge (s.pt k) (t.pt n)) := by
  obtain ⟨j,above,pastGood⟩ := rules.fresh (n := n) (fun a => s.row a.val) (fun a => s.pt a.val)
  let rows := appendAt s.row n j
  have oldRows (k : Nat) (hk : k < n) : rows k = s.row k := by
    simp [rows,appendAt,Nat.ne_of_lt hk]
  have lastRow : rows n = j := by simp [rows,appendAt]
  have eligible (a : Fin n) : Good (s.pt a.val) (rows i) := by
    rcases Nat.eq_or_lt_of_le onTime with rfl | hi
    · rw [lastRow]; exact pastGood a
    · rw [oldRows i hi]; exact s.good a.val i a.isLt hi
  obtain ⟨x,cell,clean,newGood⟩ := rules.pick (n := n) (rows i) c
    (fun a => s.pt a.val) (fun b => rows b.val) eligible
  let pts := appendAt s.pt n x
  have oldPts (k : Nat) (hk : k < n) : pts k = s.pt k := by
    simp [pts,appendAt,Nat.ne_of_lt hk]
  have lastPt : pts n = x := by simp [pts,appendAt]
  have good (a b : Nat) (ha : a < n+1) (hb : b < n+1) : Good (pts a) (rows b) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | h
    · rw [lastPt]; exact newGood ⟨b,hb⟩
    · rw [oldPts a h]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | h'
      · rw [lastRow]; exact pastGood ⟨a,h⟩
      · rw [oldRows b h']; exact s.good a b h h'
  refine ⟨⟨rows,pts,good⟩,fun k hk => ⟨oldRows k hk,oldPts k hk⟩,?_,?_,?_⟩
  · intro k hk
    change s.row k < rows n
    rw [lastRow]; exact above ⟨k,hk⟩
  · change Cell (rows i) c (pts n)
    rw [lastPt]; exact cell
  · intro k hk
    change ¬ Edge (s.pt k) (pts n)
    rw [lastPt]; exact clean ⟨k,hk⟩

/-- An on-time schedule that requests every slot/cell pair produces a
selection in all cells of each adaptively opened row. Earlier points have
no edge to later ones, and every selected point is good into every opened
row. The two input rules involve only finite sets of points and rows. -/
theorem independent_selection {X : Type u} [Nonempty X] {Cell Edge Good}
    (rules : Rules X Cell Edge Good) (slot cell : Nat → Nat)
    (onTime : ∀ n, slot n ≤ n) (fair : ∀ i c, ∃ n, slot n = i ∧ cell n = c) :
    ∃ (r : Nat → Nat) (p : Nat → X),
      (∀ i j, i < j → r i < r j) ∧
      (∀ n, Cell (r (slot n)) (cell n) (p n)) ∧
      (∀ i c, ∃ n, slot n = i ∧ Cell (r i) c (p n)) ∧
      (∀ i j, i < j → ¬ Edge (p i) (p j)) ∧ (∀ i j, Good (p i) (r j)) := by
  classical
  let init : Stage X Good 0 := ⟨fun _ => 0,fun _ => Classical.choice inferInstance,
    fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  let s (n : Nat) : Stage X Good n := Nat.rec init (fun k t =>
    Classical.choose (advance rules t (slot k) (cell k) (onTime k))) n
  have step (n : Nat) := Classical.choose_spec (advance rules (s n) (slot n) (cell n) (onTime n))
  let r (i : Nat) := (s (i+1)).row i
  let p (i : Nat) := (s (i+1)).pt i
  have stable (i n : Nat) (h : i < n) : (s n).row i = r i ∧ (s n).pt i = p i := by
    induction h with
    | refl => exact ⟨rfl,rfl⟩
    | step h ih =>
      have prev := (step _).1 i h
      exact ⟨prev.1.trans ih.1,prev.2.trans ih.2⟩
  have chosen (n : Nat) : Cell (r (slot n)) (cell n) (p n) := by
    have atStage : Cell ((s (n+1)).row (slot n)) (cell n) (p n) := (step n).2.2.1
    rw [(stable _ _ (Nat.lt_succ_of_le (onTime n))).1] at atStage
    exact atStage
  refine ⟨r,p,?_,chosen,?_,?_,?_⟩
  · intro i j h
    have lt : (s j).row i < r j := (step j).2.1 i h
    rw [(stable i j h).1] at lt
    exact lt
  · intro i c
    obtain ⟨n,hi,hc⟩ := fair i c
    exact ⟨n,hi,hi ▸ hc ▸ chosen n⟩
  · intro i j h
    have no : ¬ Edge ((s j).pt i) (p j) := (step j).2.2.2 i h
    rw [(stable i j h).2] at no
    exact no
  · intro i j
    let n := max i j + 1
    have hi : i < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hj : j < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have good := (s n).good i j hi hj
    rw [(stable i n hi).2,(stable j n hj).1] at good
    exact good

end W97AdaptiveRows
