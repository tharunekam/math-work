import SubcubeFiber

/-! An internal binary-tree node supplies a free coordinate. Its bit selects
one child. Rows in each child retain their literals and acquire the one
literal selecting that child. -/
namespace MathFleet.W58.Subcube.Tree
open scoped symmDiff

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq K]

abbrev Branch (I J : Type) := Unit ⊕ (I ⊕ J)

def root (I J : Type) : Branch I J := Sum.inl ()

def left (I J : Type) : I ↪ Branch I J :=
  ⟨fun i => Sum.inr (Sum.inl i), by intro i j h; simpa using h⟩

def right (I J : Type) : J ↪ Branch I J :=
  ⟨fun j => Sum.inr (Sum.inr j), by intro i j h; simpa using h⟩

noncomputable def restrict (e : I ↪ K) (x : Finset K) : Finset I := by
  classical
  exact Finset.univ.filter fun i => e i ∈ x

@[simp] theorem mem_restrict (e : I ↪ K) (x : Finset K) (i : I) :
    i ∈ restrict e x ↔ e i ∈ x := by classical simp [restrict]

theorem restrict_toggle (e : I ↪ K) (x : Finset K) (i : I) :
    restrict e (x ∆ {e i}) = restrict e x ∆ {i} := by
  classical
  ext k
  simp [Finset.mem_symmDiff]

def gate (e : I ↪ K) (u : K) (b : Bool) (r : Row I) : Row K :=
  { enabled := r.enabled
    pos := if b then insert u (r.pos.map e) else r.pos.map e
    neg := if b then r.neg.map e else insert u (r.neg.map e) }

theorem forall_map_lit (e : I ↪ K) (s : Finset I) (p : K → Prop) :
    (∀ k ∈ s.map e, p k) ↔ ∀ i ∈ s, p (e i) := by
  constructor
  · intro h i hi
    exact h _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    exact h i hi

theorem gate_holds (e : I ↪ K) (u : K) (b : Bool) (r : Row I) (x : Finset K) :
    (gate e u b r).Holds x ↔ (if b then u ∈ x else u ∉ x) ∧ r.Holds (restrict e x) := by
  cases b <;> simp [gate, Row.Holds, forall_map_lit, and_assoc, and_left_comm, and_comm]

def rows (r : I → Row I) (s : J → Row J) : Branch I J → Row (Branch I J)
  | Sum.inl _ => ⟨true, ∅, ∅⟩
  | Sum.inr (Sum.inl i) => gate (left I J) (root I J) false (r i)
  | Sum.inr (Sum.inr j) => gate (right I J) (root I J) true (s j)

@[simp] theorem root_holds (r : I → Row I) (s : J → Row J) (x : Finset (Branch I J)) :
    (rows r s (root I J)).Holds x := by simp [root, rows, Row.Holds]

@[simp] theorem left_holds (r : I → Row I) (s : J → Row J) (i : I)
    (x : Finset (Branch I J)) :
    (rows r s (left I J i)).Holds x ↔ root I J ∉ x ∧ (r i).Holds (restrict (left I J) x) := by
  exact gate_holds _ _ false _ x

@[simp] theorem right_holds (r : I → Row I) (s : J → Row J) (j : J)
    (x : Finset (Branch I J)) :
    (rows r s (right I J j)).Holds x ↔ root I J ∈ x ∧ (s j).Holds (restrict (right I J) x) := by
  exact gate_holds _ _ true _ x

theorem free (r : I → Row I) (s : J → Row J)
    (hr : ∀ i, (r i).FreeAt i) (hs : ∀ j, (s j).FreeAt j) :
    ∀ k, (rows r s k).FreeAt k := by
  rintro (u | (i | j))
  · simp [rows, Row.FreeAt]
  · have hh := hr i
    simpa [rows, gate, Row.FreeAt, root, left, Finset.mem_map] using hh
  · have hh := hs j
    simpa [rows, gate, Row.FreeAt, root, right, Finset.mem_map] using hh

theorem squareFree (r : I → Row I) (s : J → Row J) (hr : SquareFree r) (hs : SquareFree s) :
    SquareFree (rows r s) := by
  intro x k l hkl hk hl hkl' hlk'
  rcases k with u | (i | j) <;> rcases l with v | (i' | j')
  · exact hkl (by cases u; cases v; rfl)
  · cases u
    have a := (left_holds r s i' x).mp hl
    have b := (left_holds r s i' (x ∆ {root I J})).mp hlk'
    simpa [Finset.mem_symmDiff, a.1] using b.1
  · cases u
    have a := (right_holds r s j' x).mp hl
    have b := (right_holds r s j' (x ∆ {root I J})).mp hlk'
    simpa [Finset.mem_symmDiff, a.1] using b.1
  · cases v
    have a := (left_holds r s i x).mp hk
    have b := (left_holds r s i (x ∆ {root I J})).mp hkl'
    simpa [Finset.mem_symmDiff, a.1] using b.1
  · have hi := ((left_holds r s i x).mp hk).2
    have hi' := ((left_holds r s i' x).mp hl).2
    have hit := ((left_holds r s i (x ∆ {left I J i'})).mp hkl').2
    have hi't := ((left_holds r s i' (x ∆ {left I J i})).mp hlk').2
    rw [restrict_toggle] at hit hi't
    exact hr _ i i' (fun he => hkl (congrArg (left I J) he)) hi hi' hit hi't
  · exact ((left_holds r s i x).mp hk).1 ((right_holds r s j' x).mp hl).1
  · cases v
    have a := (right_holds r s j x).mp hk
    have b := (right_holds r s j (x ∆ {root I J})).mp hkl'
    simpa [Finset.mem_symmDiff, a.1] using b.1
  · exact ((left_holds r s i' x).mp hl).1 ((right_holds r s j x).mp hk).1
  · have hj := ((right_holds r s j x).mp hk).2
    have hj' := ((right_holds r s j' x).mp hl).2
    have hjt := ((right_holds r s j (x ∆ {right I J j'})).mp hkl').2
    have hj't := ((right_holds r s j' (x ∆ {right I J j})).mp hlk').2
    rw [restrict_toggle] at hjt hj't
    exact hs _ j j' (fun he => hkl (congrArg (right I J) he)) hj hj' hjt hj't

theorem active_card (r : I → Row I) (s : J → Row J) (x : Finset (Branch I J)) :
    (active (rows r s) x).card =
      1 + if root I J ∈ x then (active s (restrict (right I J) x)).card
          else (active r (restrict (left I J) x)).card := by
  classical
  by_cases h : root I J ∈ x
  · have he : active (rows r s) x =
        insert (root I J) ((active s (restrict (right I J) x)).map (right I J)) := by
      ext k
      rcases k with u | (i | j)
      · cases u
        change (root I J ∈ active _ _) ↔ _
        simp
      · change (left I J i ∈ active _ _) ↔ _
        simp [h, Finset.mem_map, left, right, root]
      · change (right I J j ∈ active _ _) ↔ _
        simp [h, Finset.mem_map, left, right, root]
    rw [he, if_pos h, Finset.card_insert_of_notMem]
    · simp [Nat.add_comm]
    · simp [Finset.mem_map, root, right]
  · have he : active (rows r s) x =
        insert (root I J) ((active r (restrict (left I J) x)).map (left I J)) := by
      ext k
      rcases k with u | (i | j)
      · cases u
        change (root I J ∈ active _ _) ↔ _
        simp
      · change (left I J i ∈ active _ _) ↔ _
        simp [h, Finset.mem_map, left, right, root]
      · change (right I J j ∈ active _ _) ↔ _
        simp [h, Finset.mem_map, left, right, root]
    rw [he, if_neg h, Finset.card_insert_of_notMem]
    · simp [Nat.add_comm]
    · simp [Finset.mem_map, root, left]

structure Perfect (h : ℕ) where
  I : Type
  [fintype : Fintype I]
  [decEq : DecidableEq I]
  row : I → Row I
  ownFree : ∀ i, (row i).FreeAt i
  square : SquareFree row
  order : Fintype.card I + 1 = 2 ^ h
  degree : ∀ x, (active row x).card = h

attribute [instance] Perfect.fintype Perfect.decEq

noncomputable def perfect : (h : ℕ) → Perfect h
  | 0 =>
    { I := Empty, row := Empty.elim, ownFree := fun i => nomatch i,
      square := by intro x i; exact Empty.elim i, order := by simp,
      degree := by intro x; simp [active] }
  | h+1 =>
    let w := perfect h
    { I := Branch w.I w.I, row := rows w.row w.row,
      ownFree := free _ _ w.ownFree w.ownFree,
      square := squareFree _ _ w.square w.square,
      order := by
        have ho := w.order
        simp only [Branch, Fintype.card_sum, Fintype.card_unit, pow_succ]
        omega,
      degree := by
        intro x
        rw [active_card]
        split <;> simp [w.degree, Nat.add_comm] }

#print axioms squareFree
#print axioms active_card
#print axioms perfect
end MathFleet.W58.Subcube.Tree
