import Std

namespace Ramsey552

/-- Distinct incidence columns meet in at most one row.
For the adjacency matrix of a simple graph this is equivalent to excluding four-cycles. -/
def LinearIncidence {R V : Type} (rows : R → List V) : Prop :=
  ∀ {u v : V}, u ≠ v → ∀ {i j : R},
    u ∈ rows i → v ∈ rows i → u ∈ rows j → v ∈ rows j → i = j

private theorem sum_nonneg_of_entries {V : Type} (w : V → Int) (l : List V)
    (h : ∀ x ∈ l, 0 ≤ w x) : 0 ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ha := h x (by simp)
    have hb := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_pos_of_entry {V : Type} (w : V → Int) (l : List V)
    (h : ∀ x ∈ l, 0 ≤ w x) (x : V) (hx : x ∈ l) (hp : 0 < w x) :
    0 < (l.map w).sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    have ht : ∀ z ∈ ys, 0 ≤ w z := fun z hz => h z (by simp [hz])
    have hy := h y (by simp)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with heq | hmem
    · subst y
      have hs := sum_nonneg_of_entries w ys ht
      omega
    · have hs := ih ht hmem
      omega

private theorem opposite_in_row {V : Type} (w : V → Int) (l : List V)
    (zeroSum : (l.map w).sum = 0) {v : V} (hv : v ∈ l) (pos : 0 < w v) :
    ∃ u ∈ l, w u < 0 := by
  classical
  apply Classical.byContradiction
  intro h
  have hh (x : V) (hx : x ∈ l) : 0 ≤ w x := by
    by_cases neg : w x < 0
    · exact False.elim (h ⟨x, hx, neg⟩)
    · omega
  have hs := sum_pos_of_entry w l hh v hv pos
  omega

/-- Any integer null vector with a positive entry at v has a different negative
column for each row incident with v. The assignment also records the incident row. -/
theorem negative_witnesses {R V : Type} (rows : R → List V)
    (linear : LinearIncidence rows) (w : V → Int)
    (balanced : ∀ r, ((rows r).map w).sum = 0) (v : V) (pos : 0 < w v) :
    ∃ f : {r // v ∈ rows r} → {u // w u < 0},
      (∀ r, (f r).val ∈ rows r.val) ∧
      (∀ i j, f i = f j → i = j) := by
  classical
  have ex (r : {r // v ∈ rows r}) :=
    opposite_in_row w (rows r.val) (balanced r.val) r.property pos
  let f (r : {r // v ∈ rows r}) : {u // w u < 0} :=
    ⟨Classical.choose (ex r), (Classical.choose_spec (ex r)).2⟩
  have incident (r : {r // v ∈ rows r}) : (f r).val ∈ rows r.val :=
    (Classical.choose_spec (ex r)).1
  refine ⟨f, incident, ?_⟩
  intro i j he
  have distinct : v ≠ (f i).val := by
    intro eq
    have hn := (f i).property
    rw [← eq] at hn
    omega
  apply Subtype.ext
  exact linear distinct i.property (incident i) j.property (by rw [he]; exact incident j)

end Ramsey552

#print axioms Ramsey552.negative_witnesses
