import HCPathReciprocity

namespace TableauFleet

/-- Extend any previously certified prefix and record the set of endpoint
observations of the actual successive forward evaluations. -/
theorem hcForwardWalk_history_visits {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (p : Cell) (covered : HCSuffixCovered s active p)
    (fuel : ℕ) (initial t : HCGrid) (a : Cell) (xs : List Cell)
    (history : HCSlideHistory s p initial t a xs) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    ∃ ys, HCSlideHistory s p initial (hcForwardWalk s fuel t a).1 (hcForwardWalk s fuel t a).2 ys ∧
      ∀ z ∈ ys, z ∈ xs ∨ ∃ m ≤ fuel, (hcForwardWalk s m t a).2 = z := by
  induction fuel generalizing t a xs with
  | zero => exact ⟨xs, history, fun _ hz => Or.inl hz⟩
  | succ fuel ih =>
    have bounds := history.trace.pivot_le
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop =>
      exact ⟨xs,by simpa only [hcForwardWalk,ch] using history,fun _ hz => Or.inl hz⟩
    | right =>
      have hb := R.next a ha _ (hcRightSupported s t a ch) (Or.inl rfl)
      have e : hcEdge a (hcRight a) := Or.inl rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcRight] using hcBackDir_after_right t covered ord (R.subset a ha) hb bounds.2)
      obtain ⟨hord,hpred⟩ := hcAdvance_right R t a ha ord pred ch
      obtain ⟨ys, hy, visits⟩ := ih _ _ _
        (by simpa [hcStepSign,hcRight] using hst) hb hord hpred
      refine ⟨ys,by simpa only [hcForwardWalk,ch] using hy,fun z hz => ?_⟩
      rcases visits z hz with old | ⟨m,hm,eq⟩
      · rcases List.mem_cons.mp old with he | prior
        · have first : (hcForwardWalk s 1 t a).2 = hcRight a := by
            rw [hcForwardWalk,ch]
            rfl
          exact Or.inr ⟨1, by omega, first.trans he.symm⟩
        · exact Or.inl prior
      · exact Or.inr ⟨m+1,by omega,by simpa only [hcForwardWalk,ch] using eq⟩
    | down =>
      have hb := R.next a ha _ (hcDownSupported s t a ch) (Or.inr rfl)
      have e : hcEdge a (hcDown a) := Or.inr rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcDown] using hcBackDir_after_down t covered ord (R.subset a ha) hb bounds.1)
      obtain ⟨hord,hpred⟩ := hcAdvance_down R t a ha ord pred ch
      obtain ⟨ys, hy, visits⟩ := ih _ _ _
        (by simpa [hcStepSign,hcDown] using hst) hb hord hpred
      refine ⟨ys,by simpa only [hcForwardWalk,ch] using hy,fun z hz => ?_⟩
      rcases visits z hz with old | ⟨m,hm,eq⟩
      · rcases List.mem_cons.mp old with he | prior
        · have first : (hcForwardWalk s 1 t a).2 = hcDown a := by
            rw [hcForwardWalk,ch]
            rfl
          exact Or.inr ⟨1, by omega, first.trans he.symm⟩
        · exact Or.inl prior
      · exact Or.inr ⟨m+1,by omega,by simpa only [hcForwardWalk,ch] using eq⟩

theorem hcForwardWalk_reciprocal_visits {shape : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion shape.cells active) (p : Cell) (covered : HCSuffixCovered shape.cells active p)
    (t : HCGrid) (hp : p ∈ active) (ord : HCOrderedExcept active (hcNormal t) p)
    (pred : HCPredecessorBound active (hcNormal t) p) (path : List Cell)
    (ok : let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
          hcBackPath shape.cells out.1 p (shape.cells.card + 1) out.2 = some path) :
    ∀ z ∈ path, ∃ m ≤ hcFuel shape.cells, (hcForwardWalk shape.cells m t p).2 = z := by
  let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
  obtain ⟨ys,hy,visits⟩ := hcForwardWalk_history_visits R p covered _ t t p [p]
    (hcSlideHistory_start _ _ _) hp ord pred
  obtain ⟨hend,_,_⟩ := hcWalk_order_except R (hcFuel shape.cells) t p hp ord pred
  have room := hcRank_succ_le_card (μ := shape) (R.subset _ hend)
  have truly := hy.readback out.1 (fun _ _ => rfl) (shape.cells.card+1) (by omega)
  have h : ys = path := Option.some.inj (truly.symm.trans ok)
  subst path
  intro z hz
  rcases visits z hz with root | later
  · exact ⟨0,Nat.zero_le _,(List.mem_singleton.mp root).symm⟩
  · exact later

end TableauFleet
