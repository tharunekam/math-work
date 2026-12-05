import HCReverseOrder

namespace TableauFleet

theorem hcBackRight_opposite {s : Finset Cell} {t : HCGrid} {p b x : Cell}
    (square : hcDown x = hcRight b) (pc : p.2 ≤ b.2) (hb : b ∈ s) (hx : x ∈ s)
    (dir : hcBackDir s t p (hcRight b) = .right) :
    hcNormal t x ≤ hcNormal t b - 1 := by
  have hr := congrArg Prod.fst square
  have hj := congrArg Prod.snd square
  change x.1+1 = b.1 at hr
  change x.2 = b.2+1 at hj
  have col : p.2 < (hcRight b).2 := by change p.2 < b.2+1; omega
  have row : 0 < (hcRight b).1 := by change 0 < b.1; omega
  have left : ((hcRight b).1,(hcRight b).2-1) = b := by simp [hcRight]
  have above : ((hcRight b).1-1,(hcRight b).2) = x :=
    Prod.ext (by change b.1-1 = x.1; omega) hj.symm
  have comp : t b - 1 > t x := by
    by_contra hn
    simp [hcBackDir,col,row,left,above,hcRead,hb,hx,hcBackwardChoice,hn] at dir
  unfold hcNormal
  omega

theorem hcBackDown_opposite {s : Finset Cell} {t : HCGrid} {p b x : Cell}
    (square : hcRight x = hcDown b) (pc : p.2 ≤ x.2) (hb : b ∈ s) (hx : x ∈ s)
    (dir : hcBackDir s t p (hcDown b) = .down) :
    hcNormal t x ≤ hcNormal t b := by
  have hr := congrArg Prod.fst square
  have hj := congrArg Prod.snd square
  change x.1 = b.1+1 at hr
  change x.2+1 = b.2 at hj
  have col : p.2 < (hcDown b).2 := by change p.2 < b.2; omega
  have row : 0 < (hcDown b).1 := Nat.zero_lt_succ _
  have above : ((hcDown b).1-1,(hcDown b).2) = b := by simp [hcDown]
  have left : ((hcDown b).1,(hcDown b).2-1) = x :=
    Prod.ext hr.symm (by change b.2-1 = x.2; omega)
  have comp : ¬ t x - 1 > t b := by
    intro hh
    simp [hcBackDir,col,row,left,above,hcRead,hb,hx,hcBackwardChoice,hh] at dir
  unfold hcNormal
  omega

theorem hcRight_injective : Function.Injective hcRight := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [hcRight] using h

theorem hcDown_injective : Function.Injective hcDown := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [hcDown] using h

theorem hcReverseAdvance_right {shape : YoungDiagram} {A : Set Cell} {p b : Cell}
    (R : HCActiveRegion shape.cells A) (covered : HCSuffixCovered shape.cells A p)
    (t : HCGrid) (hb : b ∈ A) (ha : hcRight b ∈ A) (pc : p.2 ≤ b.2)
    (dir : hcBackDir shape.cells t p (hcRight b) = .right)
    (ord : HCOrderedExcept A (hcNormal t) (hcRight b))
    (bridge : HCReverseBridge A (hcNormal t) (hcRight b)) :
    let v := hcNormal (hcUndoEdge (hcRight b) b t)
    HCOrderedExcept A v b ∧ HCReverseBridge A v b := by
  let a := hcRight b
  have edge : hcEdge b a := Or.inl rfl
  have less := ord b hb a ha edge (hc_ne_right b)
  have incoming (x : Cell) (hx : x ∈ A) (xa : hcEdge x a) (xb : x ≠ b) :
      hcNormal t x ≤ hcNormal t b - 1 := by
    rcases xa with h | h
    · exact (xb (hcRight_injective h.symm)).elim
    · exact hcBackRight_opposite h.symm pc (R.subset b hb) (R.subset x hx) dir
  dsimp only
  rw [hcUndoRight_normal]
  constructor
  · apply hcReverse_order_move edge hb ord _ _ less incoming
    intro q hq aq
    simpa [a,hcRight] using bridge b hb edge q hq aq
  · apply hcReverse_bridge_move edge hb ord
    intro x hx xb
    have le := ord x hx b hb xb (by
      intro eq
      have h1 := hcEdge_rank xb
      have h2 := hcEdge_rank edge
      change x = a at eq
      rw [eq] at h1
      omega)
    rcases xb with horiz | vert
    · have row := congrArg Prod.fst horiz
      change b.1 = x.1 at row
      simp only [if_pos row.symm]; omega
    · have row := congrArg Prod.fst vert
      change b.1 = x.1+1 at row
      have diff : x.1 ≠ b.1 := by omega
      simp only [if_neg diff, sub_zero]
      let z := hcRight x
      have square : hcDown z = a := calc
        hcDown z = hcRight (hcDown x) := rfl
        _ = a := congrArg hcRight vert.symm
      have hr : z.1 ≤ a.1 := by change x.1 ≤ b.1; omega
      have cz := congrArg Prod.snd square
      have hz : z ∈ shape.cells := shape.up_left_mem hr (le_of_eq cz) (R.subset a ha)
      have after : p.2 < z.2 := by
        have col := congrArg Prod.snd vert
        change b.2 = x.2 at col
        change p.2 < x.2+1; omega
      have zA := covered z hz (Or.inl after)
      have xna : x ≠ a := by
        intro h
        have hi := congrArg Prod.fst h
        change x.1 = b.1 at hi
        omega
      exact (ord x hx z zA (Or.inl rfl) xna).trans
        (hcBackRight_opposite square pc (R.subset b hb) hz dir)

theorem hcReverseAdvance_down {shape : YoungDiagram} {A : Set Cell} {p b : Cell}
    (R : HCActiveRegion shape.cells A) (after : ∀ c ∈ A, p.2 ≤ c.2)
    (t : HCGrid) (hb : b ∈ A) (ha : hcDown b ∈ A)
    (dir : hcBackDir shape.cells t p (hcDown b) = .down)
    (ord : HCOrderedExcept A (hcNormal t) (hcDown b))
    (bridge : HCReverseBridge A (hcNormal t) (hcDown b)) :
    let v := hcNormal (hcUndoEdge (hcDown b) b t)
    HCOrderedExcept A v b ∧ HCReverseBridge A v b := by
  let a := hcDown b
  have edge : hcEdge b a := Or.inr rfl
  have less := ord b hb a ha edge (hc_ne_down b)
  have incoming (x : Cell) (hx : x ∈ A) (xa : hcEdge x a) (xb : x ≠ b) :
      hcNormal t x ≤ hcNormal t b := by
    rcases xa with h | h
    · exact hcBackDown_opposite h.symm (after x hx) (R.subset b hb) (R.subset x hx) dir
    · exact (xb (hcDown_injective h.symm)).elim
  dsimp only
  rw [hcUndoDown_normal]
  constructor
  · have marker : hcNormal t b ≤ hcNormal t (hcDown b) + 1 := by
      change hcNormal t b ≤ hcNormal t a + 1
      omega
    apply hcReverse_order_move edge hb ord _ _ marker incoming
    intro q hq aq
    simpa [a,hcDown] using bridge b hb edge q hq aq
  · apply hcReverse_bridge_move edge hb ord
    intro x hx xb
    have xna : x ≠ a := by
      intro h
      have r1 := hcEdge_rank xb
      have r2 := hcEdge_rank edge
      rw [h] at r1
      omega
    have le := ord x hx b hb xb xna
    split <;> omega

end TableauFleet
