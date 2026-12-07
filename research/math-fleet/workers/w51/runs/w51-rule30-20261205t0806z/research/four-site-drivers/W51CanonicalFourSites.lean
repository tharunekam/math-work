import W51OriginalR2
import W51SparseFourPhysical

namespace W51.CanonicalFourSites
open OMA.R_Rule30_centerColumn_not_eventually_periodic_R2 (H1 H2)
open W51.ForcedSparseSeed (place Ordered)

def Covered (p : Nat) (X : Nat → Nat → Bool) :=
  p≤9 ∧ ∃ xs : List Nat, Ordered 0 xs ∧ xs.length≤4 ∧ ∀ j,X 0 j=(place 0 xs).testBit j

/-- The complement of the infinite low-population family settled by the
four-site certificate. These are the exact two western equations in the
published Hee-San reduction, with both word types allowed. -/
def Remaining : Prop :=
  ∀ (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat), 0<p →
    (∀ t,w (t+p)=w t) → (∃ t,w t=true) →
    (∃ K,∀ j,K≤j → X 0 j=false) →
    (∀ t,X (t+1) 0=xor (X t 1) (X t 0 || w t)) →
    (∀ t j,X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) →
    ¬Covered p X → ∃ t,w t=true ∧ X t 0=w (t+1)

theorem covered (p : Nat) (pos : 0<p) (w : Nat → Bool) (X : Nat → Nat → Bool)
    (period : ∀ t,w (t+p)=w t) (black : ∃ t,w t=true)
    (dynamics : W51.ForcedHalf.Evolves w X) (family : Covered p X) :
    ∃ t,t≤W51.SparseFour.deadline p ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨bound,xs,order,size,seed⟩ := family
  exact W51.SparseFour.physical p xs order size pos bound w period black X dynamics seed

theorem both_iff_remaining : (H1 ∧ H2) ↔ Remaining := by
  classical
  constructor
  · rintro ⟨one,two⟩ w X p pos period nonempty finite wall inner _
    by_cases together : ∃ t,w t=true ∧ w (t+1)=true
    · exact one w X p pos period together finite wall inner
    · have isolated (t : Nat) (on : w t=true) : w (t+1)=false := by
        cases e : w (t+1) with
        | false => rfl
        | true => exact False.elim (together ⟨t,on,e⟩)
      exact two w X p pos period nonempty isolated finite wall inner
  · intro remaining
    have allWords (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat)
        (pos : 0<p) (period : ∀ t,w (t+p)=w t) (nonempty : ∃ t,w t=true)
        (finite : ∃ K,∀ j,K≤j → X 0 j=false) (ev : W51.ForcedHalf.Evolves w X) :
        ∃ t,w t=true ∧ X t 0=w (t+1) := by
      by_cases family : Covered p X
      · obtain ⟨t,_,on,hit⟩ := covered p pos w X period nonempty ev family
        exact ⟨t,on,hit⟩
      · exact remaining w X p pos period nonempty finite ev.1 ev.2 family
    constructor
    · intro w X p pos period adjacent finite wall inner
      obtain ⟨t,on,_⟩ := adjacent
      exact allWords w X p pos period ⟨t,on⟩ finite ⟨wall,inner⟩
    · intro w X p pos period nonempty _ finite wall inner
      exact allWords w X p pos period nonempty finite ⟨wall,inner⟩

theorem center_of_remaining (remaining : Remaining) :
    type_of% @Rule30.centerColumn_not_eventually_periodic := by
  obtain ⟨one,two⟩ := both_iff_remaining.mpr remaining
  exact OMA.R_Rule30_centerColumn_not_eventually_periodic_R2.main one two

#print axioms covered
#print axioms both_iff_remaining
#print axioms center_of_remaining
end W51.CanonicalFourSites
