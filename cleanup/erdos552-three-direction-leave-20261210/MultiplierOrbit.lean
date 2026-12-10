import Mathlib

namespace Erdos552.MultiplierOrbit

/-- Cross-correlation mass forces total overlap. -/
theorem full_overlap (q c outer inner : ℤ)
    (hc : c ≤ q - 1)
    (htotal : outer + inner = (q - 1)^2)
    (hout : (q - 1)*(q - 2) ≤ outer)
    (hin : inner + 2*c = 3*(q - 1)) :
    c = q - 1 := by
  nlinarith

/-- Distinct ordered differences of a finite set fit in the nonzero group elements. -/
theorem difference_bound {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (s : Finset A)
    (hi : Set.InjOn (fun z : A × A => z.1 - z.2)
      (↑s.offDiag : Set (A × A))) :
    s.card * s.card - s.card ≤ Fintype.card A - 1 := by
  classical
  have hm : Set.MapsTo (fun z : A × A => z.1 - z.2)
      (↑s.offDiag : Set (A × A))
      (↑(Finset.univ.erase (0 : A)) : Set A) := by
    intro z hz
    have hz' : z.1 ≠ z.2 := (Finset.mem_offDiag.mp hz).2.2
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hz', Finset.mem_univ _⟩
  have h := Finset.card_le_card_of_injOn _ hm hi
  rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ (0 : A)),
    Finset.card_univ] at h
  exact h

/-- Injective differences after any embedding also give the scalar difference bound. -/
theorem orbit_bound {A B : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (s : Finset A) (f : A → B)
    (hi : Set.InjOn (fun z : A × A => f (z.1 - z.2))
      (↑s.offDiag : Set (A × A))) :
    s.card * s.card - s.card ≤ Fintype.card A - 1 := by
  apply difference_bound s
  intro a ha b hb hab
  apply hi ha hb
  exact congrArg f hab

end Erdos552.MultiplierOrbit

#print axioms Erdos552.MultiplierOrbit.full_overlap
#print axioms Erdos552.MultiplierOrbit.difference_bound
#print axioms Erdos552.MultiplierOrbit.orbit_bound
