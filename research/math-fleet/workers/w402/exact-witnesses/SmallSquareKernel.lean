import CycleEnumeration

namespace W402.ShortCycleBound.DefectCount

open SimpleGraph

inductive SquareAction where
  | back (row : ℕ)
  | square (left right : ℕ)
  deriving Inhabited

structure SmallRow where
  chords : EdgeList
  pivot : ℕ
  seen : List ℕ
  actions : List SquareAction
  deriving Inhabited

def ring8 : EdgeList := (List.range 8).map fun i => (i, (i + 1) % 8)

def quota (exceptional v : ℕ) : ℕ := if v = exceptional then 2 else 3

def actionOK (db : ℕ → SmallRow) (idx n : ℕ) (edges : EdgeList) (u v : ℕ) : SquareAction → Bool
  | .back child => decide (child < idx) &&
      (db child).chords.all fun e => edgeBit edges e.1 e.2
  | .square a b => decide (a < n ∧ b < n ∧ u ≠ b ∧ a ≠ v) &&
      edgeBit edges u a && edgeBit edges b a && edgeBit edges b v

def rowOK (db : ℕ → SmallRow) (exceptional n idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < n ∧ r.seen.length < quota exceptional r.pivot) &&
    (List.range n).all fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      actionOK db idx n ((r.pivot,j) :: (r.chords ++ ring8)) r.pivot j (r.actions[j]?.getD (.back idx))

def Holds {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (edges : EdgeList) : Prop :=
  ∀ e ∈ edges, G.Adj (f e.1) (f e.2)

private theorem bit_of_holds {V : Type*} {G : SimpleGraph V} {f : ℕ → V} {E : EdgeList}
    (h : Holds G f E) {u v : ℕ} (present : edgeBit E u v = true) : G.Adj (f u) (f v) := by
  have either : (u,v) ∈ E ∨ (v,u) ∈ E := by simpa [edgeBit] using present
  rcases either with first | second
  · exact h _ first
  · exact (h _ second).symm

/-- Every row uses a genuine missing neighbor. A square witness contradicts uniqueness
of common neighbors, and every other action goes to an earlier positive-edge diagram. -/
theorem checked_rows {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → V) {n exceptional : ℕ} (onto : ∀ w, ∃ j < n, f j = w)
    (injective : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (degree : ∀ i < n, quota exceptional i ≤ G.degree (f i)) (base : Holds G f ring8)
    (unique : UniqueCommon G) (db : ℕ → SmallRow) (count : ℕ)
    (verified : ∀ i : Fin count, rowOK db exceptional n i = true) :
    ∀ i < count, Holds G f (db i).chords → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih bound chords
  let r := db i
  have ok := verified ⟨i,bound⟩
  change (decide (r.pivot < n ∧ r.seen.length < quota exceptional r.pivot) &&
    (List.range n).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      actionOK db i n ((r.pivot,j) :: (r.chords ++ ring8)) r.pivot j
        (r.actions[j]?.getD (.back i)))) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨pivot, few⟩, branches⟩ := ok
  have small : (r.seen.map f).length < G.degree (f r.pivot) := by
    rw [List.length_map]
    exact lt_of_lt_of_le few (degree _ pivot)
  obtain ⟨w, edge, outside⟩ := missing_neighbor G (f r.pivot) (r.seen.map f) small
  obtain ⟨j, within, hj⟩ := onto w
  have adj : G.Adj (f r.pivot) (f j) := by simpa only [hj] using edge
  have ne : j ≠ r.pivot := by rintro rfl; exact adj.ne rfl
  have unseen : j ∉ r.seen := fun h => outside (List.mem_map.mpr ⟨j,h,hj⟩)
  have pass := branches j (List.mem_range.mpr within)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at pass
  have good := pass.resolve_left (by simp [ne,unseen])
  let E := (r.pivot,j) :: (r.chords ++ ring8)
  have holds : Holds G f E := by
    intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · exact adj
    · rcases List.mem_append.mp rest with old | fixed
      · exact chords e old
      · exact base e fixed
  cases outcome : r.actions[j]?.getD (.back i) with
  | back child =>
    rw [outcome] at good
    change (decide (child < i) && (db child).chords.all (fun e => edgeBit E e.1 e.2)) = true at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
    apply ih child good.1 (lt_trans good.1 bound)
    intro e he
    exact bit_of_holds holds (good.2 e he)
  | square a b =>
    rw [outcome] at good
    change (((decide (a < n ∧ b < n ∧ r.pivot ≠ b ∧ a ≠ j) && edgeBit E r.pivot a) &&
      edgeBit E b a) && edgeBit E b j) = true at good
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨ha,hb,different,apart⟩,ua⟩,ba⟩,bj⟩ := good
    have unequal : f r.pivot ≠ f b := fun h => different (injective _ pivot _ hb h)
    have collapsed := unique unequal (bit_of_holds holds ua) (bit_of_holds holds ba) adj (bit_of_holds holds bj)
    exact apart (injective _ ha _ within collapsed)

def Excluded (n exceptional : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    (∀ w, ∃ j < n, f j = w) → (∀ i < n, ∀ j < n, f i = f j → i = j) →
    (∀ i < n, quota exceptional i ≤ G.degree (f i)) → Holds G f ring8 → cycleGraph 4 ⊑ G

theorem exclude_of_checked {n exceptional count root : ℕ} (db : ℕ → SmallRow)
    (rootSize : root < count) (empty : (db root).chords = [])
    (checked : ∀ i : Fin count, rowOK db exceptional n i = true) : Excluded n exceptional := by
  intro V _ G _ f onto inj degree base
  by_contra noSquare
  apply checked_rows G f onto inj degree base (uniqueCommon_of_no_square noSquare) db count checked root rootSize
  rw [empty]
  intro e member
  simp at member

end W402.ShortCycleBound.DefectCount

#print axioms W402.ShortCycleBound.DefectCount.checked_rows
#print axioms W402.ShortCycleBound.DefectCount.exclude_of_checked
