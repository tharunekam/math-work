module

public import Mathlib.Data.Nat.Prime.Defs
public import FiniteGap98
public import GapWitnesses

@[expose] public section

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

/-- Two admissible triples at inputs separated by d can use the same odd prime. -/
def SharesOddPrime (d : Nat) : Prop :=
  ∃ n p s t b u : Nat, p.Prime ∧ Odd p ∧ Eligible s t ∧ Eligible b u ∧
    p+shift s t=n ∧ p+shift b u=n+d

theorem shares_iff_attained (d : Nat) : SharesOddPrime d ↔ Attained d := by
  constructor
  · rintro ⟨n,p,s,t,b,u,_,_,hs,hb,hx,hy⟩
    exact ⟨s,t,b,u,hs,hb,Or.inl (by omega)⟩
  · rintro ⟨s,t,b,u,hs,hb,h|h⟩
    · exact ⟨3+shift s t,3,s,t,b,u,by decide,⟨1,rfl⟩,hs,hb,rfl,by omega⟩
    · exact ⟨3+shift b u,3,b,u,s,t,by decide,⟨1,rfl⟩,hb,hs,rfl,by omega⟩

/-- Every smaller positive distance admits a pair of triples sharing the prime 3. -/
theorem least_disjoint_prime_distance : IsLeast {d : Nat | 0<d ∧ ¬SharesOddPrime d} 98 := by
  simpa only [shares_iff_attained] using least_missing

#print axioms shares_iff_attained
#print axioms least_disjoint_prime_distance
#print axioms all_below98
#print axioms missing98
#print axioms least_missing
end A154258.ShiftDifference