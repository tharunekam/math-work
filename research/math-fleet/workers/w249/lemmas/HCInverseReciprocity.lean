import HCReverseAdvance

namespace TableauFleet

/-- Undo a directed static path in a moving grid. The forward recursion on
the resulting array exactly prepends that path to every continuation. -/
theorem hcUndoPath_forward_replay {shape : YoungDiagram} {A : Set Cell} {p a : Cell}
    {static : HCGrid} {xs : List Cell} (path : HCBackReads shape.cells static p a xs)
    (R : HCActiveRegion shape.cells A) (covered : HCSuffixCovered shape.cells A p)
    (after : ∀ c ∈ A, p.2 ≤ c.2) (inside : ∀ z ∈ xs, z ∈ A)
    (t : HCGrid) (agree : ∀ z, hcRank z < hcRank a → t z = static z)
    (ord : HCOrderedExcept A (hcNormal t) a) (bridge : HCReverseBridge A (hcNormal t) a) :
    HCOrderedExcept A (hcNormal (hcUndoPath xs t)) p ∧
    ∀ n, hcForwardWalk shape.cells (xs.length+n) (hcUndoPath xs t) p =
      hcForwardWalk shape.cells (n+1) t a := by
  induction path generalizing t with
  | done =>
    refine ⟨ord, fun n => ?_⟩
    change hcForwardWalk shape.cells (1+n) t p = hcForwardWalk shape.cells (n+1) t p
    rw [Nat.add_comm 1 n]
  | @west b ys staticDir tail ih =>
    have edge : hcEdge b (hcRight b) := Or.inl rfl
    have rk := hcEdge_rank edge
    have hb : b ∈ A := by obtain ⟨rest,h⟩ := tail.trace.head; apply inside; simp [h]
    have ha : hcRight b ∈ A := inside _ (by simp)
    have dir := (hcBackDir_lower_congr _ p (hcRight b) t static agree).trans staticDir
    obtain ⟨ho,hbr⟩ := hcReverseAdvance_right R covered t hb ha (after _ hb) dir ord bridge
    let u := hcUndoEdge (hcRight b) b t
    have eq (z : Cell) (hz : hcRank z < hcRank b) : u z = static z :=
      (hcUndoEdge_lower edge t z hz).trans (agree z (by omega))
    obtain ⟨finalOrd,replay⟩ := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)) u eq ho hbr
    have next := hcForward_after_undo_right R t b hb ha ord
    have undo : hcSlideEdge b (hcRight b) (hc_ne_right b) 1 u = t := by
      simpa [u,hcStepSign,hcRight] using hcApplyEdge_undo (hc_ne_right b) t
    rw [hcUndoPath_peel tail.trace]
    refine ⟨finalOrd,fun n => ?_⟩
    have len : (hcRight b :: ys).length + n = ys.length+(n+1) := by simp only [List.length_cons]; omega
    rw [len,replay (n+1)]
    have choose : hcForwardChoice (u b) (hcRead shape.cells u (hcRight b))
        (hcRead shape.cells u (hcDown b)) = .right := next
    rw [hcForwardWalk, choose, undo]
  | @north b ys staticDir tail ih =>
    have edge : hcEdge b (hcDown b) := Or.inr rfl
    have rk := hcEdge_rank edge
    have hb : b ∈ A := by obtain ⟨rest,h⟩ := tail.trace.head; apply inside; simp [h]
    have ha : hcDown b ∈ A := inside _ (by simp)
    have dir := (hcBackDir_lower_congr _ p (hcDown b) t static agree).trans staticDir
    obtain ⟨ho,hbr⟩ := hcReverseAdvance_down R after t hb ha dir ord bridge
    let u := hcUndoEdge (hcDown b) b t
    have eq (z : Cell) (hz : hcRank z < hcRank b) : u z = static z :=
      (hcUndoEdge_lower edge t z hz).trans (agree z (by omega))
    obtain ⟨finalOrd,replay⟩ := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)) u eq ho hbr
    have next := hcForward_after_undo_down R t b hb ha ord
    have undo : hcSlideEdge b (hcDown b) (hc_ne_down b) (-1) u = t := by
      simpa [u,hcStepSign,hcDown] using hcApplyEdge_undo (hc_ne_down b) t
    rw [hcUndoPath_peel tail.trace]
    refine ⟨finalOrd,fun n => ?_⟩
    have len : (hcDown b :: ys).length + n = ys.length+(n+1) := by simp only [List.length_cons]; omega
    rw [len,replay (n+1)]
    have choose : hcForwardChoice (u b) (hcRead shape.cells u (hcRight b))
        (hcRead shape.cells u (hcDown b)) = .down := next
    rw [hcForwardWalk, choose, undo]

theorem hcForwardChoice_of_ordered {s : Finset Cell} {A : Set Cell} (R : HCActiveRegion s A)
    (t : HCGrid) (a : Cell) (ha : a ∈ A) (ord : HCOrdered A (hcNormal t)) :
    hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .stop := by
  have hr (h : hcRight a ∈ s) : t a ≤ t (hcRight a) := by
    have q := ord a ha _ (R.next a ha _ h (Or.inl rfl)) (Or.inl rfl)
    change t a - (a.1 : ℤ) ≤ t (hcRight a) - (a.1 : ℤ) at q
    omega
  have hd (h : hcDown a ∈ s) : t a < t (hcDown a) := by
    have q := ord a ha _ (R.next a ha _ h (Or.inr rfl)) (Or.inr rfl)
    change t a - (a.1 : ℤ) ≤ t (hcDown a) - ((a.1+1 : ℕ) : ℤ) at q
    omega
  by_cases r : hcRight a ∈ s <;> by_cases d : hcDown a ∈ s
  all_goals simp [hcRead,hcForwardChoice,r,d,hr,hd]

/-- Every genuine successful extraction of a candidate from an ordered
active suffix is a right inverse to the forward slide. -/
theorem hcBackPath_forward_reciprocal {shape : YoungDiagram} {A : Set Cell}
    (R : HCActiveRegion shape.cells A) (p origin : Cell)
    (covered : HCSuffixCovered shape.cells A p) (after : ∀ c ∈ A, p.2 ≤ c.2)
    (t : HCGrid) (ord : HCOrdered A (hcNormal t)) (fuel : ℕ) (path : List Cell)
    (ok : hcBackPath shape.cells t p fuel origin = some path) (inside : ∀ z ∈ path, z ∈ A) :
    HCOrderedExcept A (hcNormal (hcUndoPath path t)) p ∧
      hcForwardWalk shape.cells (hcFuel shape.cells) (hcUndoPath path t) p = (t,origin) := by
  have reads := hcBackPath_reads _ _ _ _ _ _ ok
  have ha : origin ∈ A := by obtain ⟨rest,h⟩ := reads.trace.head; apply inside; simp [h]
  obtain ⟨ho,replay⟩ := hcUndoPath_forward_replay reads R covered after inside t
    (fun _ _ => rfl) (fun x hx y hy edge _ => ord x hx y hy edge)
    (hcOrdered_reverseBridge A _ origin ha ord)
  have h1 := reads.length_rank
  have h2 := Finset.le_sup (f := hcRank) (R.subset _ ha)
  have room : path.length ≤ hcFuel shape.cells := by unfold hcFuel; omega
  let n := hcFuel shape.cells - path.length
  have len : hcFuel shape.cells = path.length+n := by dsimp [n]; omega
  have stop := hcForwardChoice_of_ordered R t origin ha ord
  refine ⟨ho, ?_⟩
  rw [len, replay n]
  simp only [hcForwardWalk, stop]

end TableauFleet
