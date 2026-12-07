import W51SparseFourGlue

namespace W51.SparseFour
set_option maxHeartbeats 0
set_option maxRecDepth 400000

theorem cert0001 : band (roots 1 10) 1 1=true := by decide +kernel
theorem cert0002 : band (roots 2 34) 1 3=true := by decide +kernel
theorem cert0003 : band (roots 3 38) 1 7=true := by decide +kernel

/-- A separately checked physical result for the first three clocks is
available before the eight large certificate groups are assembled. -/
theorem physical_upto_three (p : Nat) (positive : 0<p) (small : p≤3)
    (xs : List Nat) (order : W51.ForcedSparseSeed.Ordered 0 xs) (few : xs.length≤4)
    (w : Nat → Bool) (period : ∀ t,w (t+p)=w t) (black : ∃ t,w t=true)
    (X : Nat → Nat → Bool) (dynamics : W51.ForcedHalf.Evolves w X)
    (initial : ∀ j,X 0 j=(W51.ForcedSparseSeed.place 0 xs).testBit j) :
    ∃ t,t≤deadline p ∧ w t=true ∧ X t 0=w (t+1) := by
  have ready : band (roots p (deadline p+1)) 1 (2^p-1)=true := by
    have which : p=1 ∨ p=2 ∨ p=3 := by omega
    rcases which with rfl | rfl | rfl
    · exact cert0001
    · exact cert0002
    · exact cert0003
  obtain ⟨t,before,hit⟩ := physical_of_band p (deadline p+1) positive ready xs order few w period black X dynamics initial
  exact ⟨t,by omega,hit⟩

#print axioms cert0001
#print axioms cert0002
#print axioms cert0003
#print axioms physical_upto_three
end W51.SparseFour
