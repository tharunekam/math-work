import FleetHelpers.SixAlcoved

namespace FleetHelpers.SixAlcoved
noncomputable section

def mix (p : RankWord) (w : Six) : Six :=
  ⟨arcMass 0 p.r1 w,arcMass p.r1 p.r2 w,arcMass p.r2 p.r3 w,
    arcMass p.r3 p.r4 w,arcMass p.r4 p.r5 w,arcMass p.r5 0 w⟩

theorem realizes_mix {p : RankWord} {w x : Six} (h : realizes p w x) : mix p w = x := by
  rcases x with ⟨x0,x1,x2,x3,x4,x5⟩
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  change arcMass 0 p.r1 w = x0 at h0
  change arcMass p.r1 p.r2 w = x1 at h1
  change arcMass p.r2 p.r3 w = x2 at h2
  change arcMass p.r3 p.r4 w = x3 at h3
  change arcMass p.r4 p.r5 w = x4 at h4
  change arcMass p.r5 0 w = x5 at h5
  simp only [mix,h0,h1,h2,h3,h4,h5]

def heavy (w : Six) : Prop :=
  1/3 < w.v0 ∨ 1/3 < w.v1 ∨ 1/3 < w.v2 ∨
  1/3 < w.v3 ∨ 1/3 < w.v4 ∨ 1/3 < w.v5

theorem heavy_or_covered (w : Six) (hn : nonnegative w) (hm : total w=1) :
    heavy w ∨ Covered (three w) := by
  by_cases h : heavy w
  · exact Or.inl h
  right
  apply capped_probability w hn _ hm
  exact ⟨le_of_not_gt (fun e => h (Or.inl e)),
    le_of_not_gt (fun e => h (Or.inr (Or.inl e))),
    le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inl e)))),
    le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))),
    le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))),
    le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))⟩

/-- This transfer accepts any property of six real coordinates, including a
verified polynomial upper bound on an entire simplex. -/
theorem transfer_on_hypersimplex (P : Six → Prop)
    (localBound : ∀ p ∈ catalog, ∀ w : Six, nonnegative w → total w=1 → P (mix p w))
    (x : Six) (hn : nonnegative x) (hc : atMostOne x) (hm : total x=3) : P x := by
  obtain ⟨p,hp,_,w,hw,h1,hr⟩ := coverage x hn hc hm
  exact realizes_mix hr ▸ localBound p hp w hw h1

theorem transfer_on_probability (P : Six → Prop)
    (heavyBound : ∀ w : Six, nonnegative w → total w=1 → heavy w → P (three w))
    (localBound : ∀ p ∈ catalog, ∀ v : Six, nonnegative v → total v=1 → P (mix p v))
    (w : Six) (hn : nonnegative w) (hm : total w=1) : P (three w) := by
  rcases heavy_or_covered w hn hm with h | ⟨p,hp,_,v,hv,h1,hr⟩
  · exact heavyBound w hn hm h
  exact realizes_mix hr ▸ localBound p hp v hv h1

end
end FleetHelpers.SixAlcoved
