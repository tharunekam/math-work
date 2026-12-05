import SeedLabels

/-! Finitely check the layout, the positions of the clauses, and their eight input and output facts. -/
namespace W40BitRoute

def layoutCheck (k : Circuit) (ps : List Nat) : Bool :=
  (k.descending == k.ascending.reverse) &&
  (route k).all (fun s => s.2 &&& (s.2 >>> s.1) == 0) &&
  k.copies.all (copyTest (moved (route k) ps))

theorem checkedLayout (k : Circuit) (ps : List Nat) (h : layoutCheck k ps = true) : Layout k ps := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h1,h2⟩
  obtain ⟨rev,sw⟩ := Bool.and_eq_true_iff.mp h1
  exact ⟨eq_of_beq rev, fun s hs => eq_of_beq (List.all_eq_true.mp sw s hs), List.all_eq_true.mp h2⟩

structure Cell where
  start : Nat
  zone : Nat
  row : Four

def verifies (decode : Nat → Tag) (w : Nat) (c : Cell) : Bool :=
  let p := c.start
  let z := c.zone
  let r := c.row
  decide (z*w ≤ p ∧ p < z*w + w ∧
    decode p = markSlot r.a z false ∧ decode (p+1) = markSlot r.a z true ∧
    decode (p+2) = markSlot r.b z false ∧ decode (p+3) = markSlot r.b z true ∧
    decode (p+4) = markSlot r.c z false ∧ decode (p+5) = markSlot r.c z true ∧
    decode (p+6) = markSlot r.d z false ∧ decode (p+7) = markSlot r.d z true)

theorem verified_row (decode : Nat → Tag) (w : Nat) (c : Cell) (h : verifies decode w c = true) :
    c.zone*w ≤ c.start ∧ c.start < c.zone*w + w ∧ RowAt decode c.start c.zone c.row := by
  obtain ⟨a,b,c0,c1,c2,c3,c4,c5,c6,c7⟩ := of_decide_eq_true h
  exact ⟨a,b,c0,c1,c2,c3,c4,c5,c6,c7⟩

theorem same_zone {p w a b : Nat} (al : a*w ≤ p) (ah : p < a*w+w) (bl : b*w ≤ p) (bh : p < b*w+w) : a=b := by
  by_cases lt : a < b
  · have bound := Nat.mul_le_mul_right w lt
    rw [Nat.succ_mul] at bound
    omega
  · by_cases gt : b < a
    · have bound := Nat.mul_le_mul_right w gt
      rw [Nat.succ_mul] at bound
      omega
    · omega

theorem from_cells {k : Circuit} {labels : List Nat} {width rows lane : Nat} {read : List Bool → Tag}
    (l : Layout k labels) (within : lane < rows)
    (cells : List Cell) (starts : k.starts = positions Cell.start cells)
    (validCells : cells.all (verifies (fun i => read (signature labels i)) width) = true)
    (v : Nat → Bool) (sat : ∀ c ∈ cells, models v c.row)
    (pad : Valid (At (fun b => meaning v lane (read b)) labels) k.padding)
    {seed : Nat} (init : Valid (At (fun b => meaning v lane (read b)) (moved (route k) labels)) seed)
    {n : Nat} (closed : run k width rows n seed = true) : False := by
  apply refutes l within pad _ _ init closed
  · intro i hi
    rw [starts] at hi
    obtain ⟨c,hc,rfl⟩ := positions_has _ _ i hi
    exact row_gates (verified_row _ _ _ (List.all_eq_true.mp validCells _ hc)).2.2 v lane (sat c hc)
  · intro i lo high hi
    rw [starts] at hi
    obtain ⟨c,hc,rfl⟩ := positions_has _ _ i hi
    obtain ⟨l1,l2,r⟩ := verified_row _ _ _ (List.all_eq_true.mp validCells _ hc)
    obtain rfl := same_zone lo high l1 l2
    exact row_satisfied r v (sat c hc)

end W40BitRoute
#print axioms W40BitRoute.from_cells
