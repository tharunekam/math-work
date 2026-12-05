import ReverseWestBarrier

namespace TableauFleet

/-- One plus the row of the old path as it enters a column from the left.
The number of north steps in columns strictly left of the cut gives this
row without choosing an occurrence in the list. -/
def hcColumnFloor (p : Cell) : List Cell → ℕ → ℕ
  | a :: b :: tail, k =>
      hcColumnFloor p (b :: tail) k + if b.1 < a.1 ∧ b.2 < k then 1 else 0
  | _, _ => p.1 + 1

theorem hcColumnFloor_mono (p : Cell) (xs : List Cell) : Monotone (hcColumnFloor p xs) := by
  induction xs with
  | nil => exact fun _ _ _ => le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact fun _ _ _ => le_rfl
    | cons b rest =>
      intro j k hjk
      have h := ih hjk
      change hcColumnFloor p (b :: rest) j + _ ≤ hcColumnFloor p (b :: rest) k + _
      by_cases r : b.1 < a.1 <;> by_cases u : b.2 < j <;> by_cases v : b.2 < k <;>
        simp only [r,u,v,and_self,true_and,false_and,if_true,if_false] <;> omega

theorem HCBackTrace.pivot_le {p c : Cell} {xs : List Cell} (tr : HCBackTrace p c xs) :
    p.1 ≤ c.1 ∧ p.2 ≤ c.2 := by
  induction tr with
  | done => exact ⟨le_rfl,le_rfl⟩
  | step dir _ ih =>
    obtain ⟨hi,hj⟩ := ih
    rcases dir with rfl | rfl <;> simp only [hcRight,hcDown] <;> exact ⟨by omega,by omega⟩

private theorem hcColumnFloor_peel {p b : Cell} {xs : List Cell} (tr : HCBackTrace p b xs)
    (a : Cell) (k : ℕ) : hcColumnFloor p (a :: xs) k =
      hcColumnFloor p xs k + if b.1 < a.1 ∧ b.2 < k then 1 else 0 := by
  obtain ⟨rest,rfl⟩ := tr.head
  rfl

/-- The floor is constant to the left of the pivot and to the right of the
start. Between them its value is certified by an actual horizontal edge. -/
theorem hcColumnFloor_cuts {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    (∀ k ≤ p.2, hcColumnFloor p xs k = p.1+1) ∧
    (∀ k, a.2 < k → hcColumnFloor p xs k = a.1+1) ∧
    (∀ k, p.2 < k → k ≤ a.2 → ∃ i, HCWestIn i (k-1) xs ∧ hcColumnFloor p xs k = i+1) := by
  induction tr with
  | done =>
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro k h h'
    omega
  | @step a b xs dir tail ih =>
    obtain ⟨left,right,cut⟩ := ih
    have pb := tail.pivot_le
    rcases dir with rfl | rfl
    · have keep (k : ℕ) : hcColumnFloor p (hcRight b :: xs) k = hcColumnFloor p xs k := by
        rw [hcColumnFloor_peel tail]
        simp [hcRight]
      refine ⟨fun k hk => (keep k).trans (left k hk),?_,?_⟩
      · intro k hk
        apply (keep k).trans
        exact right k (by change b.2+1 < k at hk; omega)
      · intro k hk ha
        by_cases hb : k ≤ b.2
        · obtain ⟨i,edge,hi⟩ := cut k hk hb
          exact ⟨i,HCWestIn.later _ edge,(keep k).trans hi⟩
        · have he : k=b.2+1 := by change k ≤ b.2+1 at ha; omega
          subst k
          have hfloor := (keep (b.2+1)).trans (right _ (Nat.lt_succ_self _))
          refine ⟨b.1,?_,hfloor⟩
          obtain ⟨rest,rfl⟩ := tail.head
          simpa [hcRight] using (HCWestIn.here (i := b.1) (j := b.2) rest)
    · have inside (k : ℕ) (h : k ≤ b.2) :
          hcColumnFloor p (hcDown b :: xs) k = hcColumnFloor p xs k := by
        rw [hcColumnFloor_peel tail]
        simp [hcDown,Nat.not_lt.mpr h]
      refine ⟨?_,?_,?_⟩
      · intro k hk
        exact (inside k (hk.trans pb.2)).trans (left k hk)
      · intro k hk
        change b.2 < k at hk
        rw [hcColumnFloor_peel tail, right k hk]
        simp [hcDown,hk]
      · intro k hk ha
        change k ≤ b.2 at ha
        obtain ⟨i,edge,hi⟩ := cut k hk ha
        exact ⟨i,HCWestIn.later _ edge,(inside k ha).trans hi⟩

/-- A previous reverse path creates a genuine barrier for the next pivot
in the same column. Only strict column comparisons directly below its
horizontal steps are needed. -/
theorem hcBarrier_after_path {μ : YoungDiagram} {p a : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (t : HCGrid)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    HCBackBarrier μ (hcUndoPath xs t) (hcDown p) a.2 (hcColumnFloor p xs) := by
  obtain ⟨left,_,cut⟩ := hcColumnFloor_cuts tr
  refine ⟨hcColumnFloor_mono p xs,left _ le_rfl,?_⟩
  intro c hm lo hi eqrow hne
  have hcol : p.2 < c.2 := by
    change p.2 ≤ c.2 at lo
    by_contra hn
    have ee : c.2=p.2 := by omega
    have base := left c.2 (by omega)
    apply hne
    exact Prod.ext (by change c.1 = p.1+1; omega) ee
  obtain ⟨i,edge,hh⟩ := cut c.2 hcol hi
  let j := c.2-1
  have hj : j+1=c.2 := by dsimp [j]; omega
  have he : c=(i+1,j+1) := Prod.ext (by omega) hj.symm
  have hcell : (i+1,j+1) ∈ μ := he ▸ hm
  have hs : (i+1,j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ _) hcell
  have hu : (i,j+1) ∈ μ := μ.up_left_mem (Nat.le_succ _) le_rfl hcell
  have dir := hcBackDir_below_west (next := hcDown p) edge tr t
    (by change p.2 < j+1; omega) hs hu (strict _ _ edge hs)
  rw [he,dir]
  decide

end TableauFleet
