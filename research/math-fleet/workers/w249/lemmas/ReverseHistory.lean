import ReverseColumnFloor

namespace TableauFleet

def HCAboveFloor (f : ℕ → ℕ) (xs : List Cell) : Prop := ∀ z ∈ xs, f z.2 ≤ z.1

def hcAdvanceFloor (f : ℕ → ℕ) (p : Cell) (xs : List Cell) (k : ℕ) : ℕ :=
  max (f k) (hcColumnFloor p xs k)

theorem HCBackTrace.pivot_mem {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    p ∈ xs := by
  induction tr with
  | done => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every internal column has an actual west crossing in the selected
path. Its row certifies every earlier lower bound in that column. -/
theorem hcHistory_le_floor {p a : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) (old : HCAboveFloor f xs) {k : ℕ}
    (lo : p.2 ≤ k) (hi : k ≤ a.2) : f k ≤ hcColumnFloor p xs k := by
  obtain ⟨left,_,cross⟩ := hcColumnFloor_cuts tr
  by_cases eq : k=p.2
  · subst k
    rw [left _ le_rfl]
    exact (old p tr.pivot_mem).trans (Nat.le_succ _)
  · obtain ⟨i,edge,hfloor⟩ := cross k (by omega) hi
    have positive : 0 < k := by omega
    have h := old (i,k-1+1) edge.high_mem
    change f (k-1+1) ≤ i at h
    have e : k-1+1=k := by omega
    rw [e] at h
    omega

theorem hcAdvance_inside {p a z : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) (old : HCAboveFloor f xs) (lo : p.2 ≤ z.2)
    (hi : z.2 ≤ a.2) (floor : hcColumnFloor p xs z.2 ≤ z.1) :
    hcAdvanceFloor f p xs z.2 ≤ z.1 :=
  max_le ((hcHistory_le_floor tr old lo hi).trans floor) floor

/-- A marked east endpoint of a west step is strictly above the new
floor and therefore cannot be touched by any later allowed candidate. -/
theorem hcWest_excluded {p a : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) {i j : ℕ} (edge : HCWestIn i j xs) :
    i < hcAdvanceFloor f p xs (j+1) := by
  have deriv : ∀ {u : Cell} {ys : List Cell}, HCBackTrace p u ys → HCWestIn i j ys →
      hcColumnFloor p ys (j+1)=i+1 := by
    intro u ys walk member
    induction walk with
    | done => cases member with | later _ impossible => cases impossible
    | @step u v tail dir child ih =>
      cases member with
      | here oldTail =>
        obtain ⟨r,he⟩ := child.head
        have hv : v=(i,j) := (List.cons.inj he).1.symm
        subst v
        have last := (hcColumnFloor_cuts child).2.1 (j+1) (Nat.lt_succ_self _)
        change hcColumnFloor p ((i,j)::oldTail) (j+1) + _ = i+1
        simpa [last]
      | later _ other =>
        have cap := (child.le_start (i,j+1) other.high_mem).2
        change j+1 ≤ v.2 at cap
        obtain ⟨tail',rfl⟩ := child.head
        change hcColumnFloor p (v::tail') (j+1) + (if v.1 < u.1 ∧ v.2 < j+1 then 1 else 0) = _
        simpa [Nat.not_lt.mpr cap] using ih other
  have h := deriv tr edge
  have upper := le_max_right (f (j+1)) (hcColumnFloor p xs (j+1))
  unfold hcAdvanceFloor
  omega

end TableauFleet
