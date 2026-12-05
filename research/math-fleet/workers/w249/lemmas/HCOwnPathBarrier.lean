import HCBackReads
import ReverseColumnFloor

namespace TableauFleet

theorem hcWestIn_cons_cases {i j : ℕ} {a : Cell} {xs : List Cell}
    (h : HCWestIn i j (a :: xs)) :
    (a = (i,j+1) ∧ ∃ rest, xs = (i,j) :: rest) ∨ HCWestIn i j xs := by
  cases h with
  | here rest => exact Or.inl ⟨rfl,rest,rfl⟩
  | later a h => exact Or.inr h

theorem HCBackReads.at_west {s : Finset Cell} {t : HCGrid} {p a : Cell}
    {xs : List Cell} (tr : HCBackReads s t p a xs) {i j : ℕ} (west : HCWestIn i j xs) :
    hcBackDir s t p (i,j+1) = .right := by
  induction tr with
  | done =>
    rcases hcWestIn_cons_cases west with ⟨_,ys,hy⟩ | nil
    · cases hy
    · cases nil
  | @west b ys dir tail ih =>
    rcases hcWestIn_cons_cases west with ⟨he,_⟩ | later
    · exact he ▸ dir
    · exact ih later
  | @north b ys dir tail ih =>
    rcases hcWestIn_cons_cases west with ⟨he,rest,hy⟩ | later
    · obtain ⟨us,hu⟩ := tail.trace.head
      have hb : b = (i,j) := (List.cons.inj (hu.symm.trans hy)).1
      have bad := congrArg Prod.fst he
      change b.1+1 = i at bad
      rw [hb] at bad
      omega
    · exact ih later

def hcOwnFloor (p : Cell) (path : List Cell) (j : ℕ) := hcColumnFloor p path j - 1

theorem hcOwnFloor_mono (p : Cell) (path : List Cell) : Monotone (hcOwnFloor p path) :=
  fun _ _ h => Nat.sub_le_sub_right ((hcColumnFloor_mono p path) h) 1

theorem hcColumnFloor_step_eq {p b : Cell} {ys : List Cell} (tail : HCBackTrace p b ys)
    (a : Cell) (k : ℕ) :
    hcColumnFloor p (a :: ys) k = hcColumnFloor p ys k + if b.1 < a.1 ∧ b.2 < k then 1 else 0 := by
  obtain ⟨rest,rfl⟩ := tail.head
  rfl

/-- Every vertex of the path is on or below its west-edge floor in the
same column. The subtraction converts the next-pivot barrier to the
floor for this path's own pivot. -/
theorem HCBackTrace.at_ownFloor {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (z : Cell) (hz : z ∈ xs) : hcOwnFloor p xs z.2 ≤ z.1 := by
  induction tr generalizing z with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    simp [hcOwnFloor,hcColumnFloor]
  | @step a b ys edge tail ih =>
    rcases edge with rfl | rfl
    · have same (k : ℕ) : hcOwnFloor p (hcRight b :: ys) k = hcOwnFloor p ys k := by
        simp [hcOwnFloor,hcColumnFloor_step_eq tail,hcRight]
      rw [same]
      rcases List.mem_cons.mp hz with rfl | hmem
      · have last := (hcColumnFloor_cuts tail).2.1 (b.2+1) (Nat.lt_succ_self _)
        simpa [hcOwnFloor,hcRight,last]
      · exact ih _ hmem
    · rcases List.mem_cons.mp hz with rfl | hmem
      · have bmem : b ∈ ys := by obtain ⟨rest,rfl⟩ := tail.head; simp
        have hb := ih b bmem
        simpa [hcOwnFloor,hcColumnFloor_step_eq tail,hcDown] using
          (show hcOwnFloor p ys b.2 ≤ b.1+1 by omega)
      · have hzcol := (tail.le_start z hmem).2
        simpa [hcOwnFloor,hcColumnFloor_step_eq tail,hcDown,Nat.not_lt.mpr hzcol]
          using ih z hmem

/-- The west edges on a successful path already determine a valid lower
barrier for every other backward walk in the unchanged tableau. -/
theorem hcBarrier_of_own_path {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) :
    HCBackBarrier shape t p origin.2 (hcOwnFloor p path) := by
  have reads := hcBackPath_reads shape.cells t p budget origin path ok
  obtain ⟨left,_,cuts⟩ := hcColumnFloor_cuts reads.trace
  have base : hcOwnFloor p path p.2 = p.1 := by simp [hcOwnFloor,left _ le_rfl]
  refine ⟨hcOwnFloor_mono p path,base,?_⟩
  intro c _ lo hi eqrow diff
  have hcol : p.2 < c.2 := by
    by_contra hn
    have hc : c.2 = p.2 := by omega
    exact diff (Prod.ext (by simpa [hc,base] using eqrow) hc)
  obtain ⟨i,edge,hfloor⟩ := cuts c.2 hcol hi
  have row : c.1 = i := by simpa [hcOwnFloor,hfloor] using eqrow
  have cell : c = (i,(c.2-1)+1) := Prod.ext row (by omega)
  have old := reads.at_west edge
  rw [← cell] at old
  rw [old]
  decide

theorem hcBackPath_ownFloor {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) (q : Cell)
    (hq : q ∈ shape.cells) (left : p.2 ≤ q.2) (right : q.2 ≤ origin.2)
    (below : hcOwnFloor p path q.2 ≤ q.1) :
    ∃ ys, hcBackPath shape.cells t p (shape.cells.card + 1) q = some ys ∧
      ∀ c ∈ ys, c ∈ shape ∧ p.2 ≤ c.2 ∧ c.2 ≤ origin.2 ∧ hcOwnFloor p path c.2 ≤ c.1 := by
  have room := hcRank_succ_le_card (μ := shape) hq
  exact hcBackPath_in_barrier (hcBarrier_of_own_path ok) _ q hq left right below (by omega)

/-- A comparison candidate below and weakly left of a vertex of the
original route must reach the same distinguished cell. -/
theorem hcBackPath_below_vertex {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) {q z : Cell}
    (hq : q ∈ shape.cells) (left : p.2 ≤ q.2) (hz : z ∈ path)
    (col : q.2 ≤ z.2) (row : z.1 ≤ q.1) :
    ∃ ys, hcBackPath shape.cells t p (shape.cells.card + 1) q = some ys := by
  have tr := (hcBackPath_reads _ _ _ _ _ _ ok).trace
  have below := ((hcOwnFloor_mono p path col).trans (tr.at_ownFloor z hz)).trans row
  obtain ⟨ys,hy,_⟩ := hcBackPath_ownFloor ok q hq left (col.trans (tr.le_start z hz).2) below
  exact ⟨ys,hy⟩

end TableauFleet
