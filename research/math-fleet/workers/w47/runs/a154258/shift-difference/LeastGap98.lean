import FiniteGap98
import GapWitnesses

namespace A154258.ShiftDifference

/-- A positive gap between any two parity-admissible shifts, for indices without an upper bound. -/
def Attained (d : Nat) : Prop :=
  ∃ s t b u, Eligible s t ∧ Eligible b u ∧ Gap d (shift s t) (shift b u)

theorem all_below98 {d : Nat} (pos : 0<d) (small : d<98) : Attained d := by
  obtain ⟨s,t,b,u,hs,ht,hb,hu,ad,bd,eq⟩ := GapWitnesses.below pos small
  exact ⟨s,t,b,u,⟨hs,ht,ad.imp Nat.odd_iff.mpr Nat.odd_iff.mpr⟩,
    ⟨hb,hu,bd.imp Nat.odd_iff.mpr Nat.odd_iff.mpr⟩,Or.inl eq⟩

theorem missing98 : ¬ Attained 98 := by
  rintro ⟨s,t,b,u,hs,hb,h⟩
  obtain ⟨x,y,z,w,hx,hz,gap⟩ :=
    finite_reduction 15 98 98 s t b u (by decide) (by decide) (by decide) (by decide) hs hb h
  exact no_gap98_rectangle x y z w hx hz gap

/-- 98 is the least positive integer absent from the complete difference set. -/
theorem least_missing : IsLeast {d : Nat | 0<d ∧ ¬Attained d} 98 := by
  refine ⟨⟨by decide,missing98⟩,?_⟩
  intro d h
  obtain ⟨pos,missing⟩ := h
  by_contra! small
  exact missing (all_below98 pos small)

#print axioms all_below98
#print axioms missing98
#print axioms least_missing
end A154258.ShiftDifference
