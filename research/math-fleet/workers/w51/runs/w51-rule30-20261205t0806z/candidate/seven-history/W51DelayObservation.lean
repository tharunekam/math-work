import W51SecondDelayDecode

/-! Every decoder for a reset delay lifts to the following delay by
retaining eleven more cells. The exact second-wait decoder and a pair
of concrete physical trajectories give the sharp third-wait width. -/
namespace W51.DelayObservation
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.ResetPathExact W51.ResetPathWitness

def Decodes (j k : Nat) : Prop :=
  ∀ a b, Agree k a b → delay (orbit a j)=delay (orbit b j)

theorem truncation (j k : Nat) :
    Decodes j k ↔ ∀ word, delay (orbit (word%2^k) j)=delay (orbit word j) := by
  constructor
  · intro valid word
    exact valid _ _ (mod_agree k word)
  · intro valid a b same
    have eq := mod_of_agree same
    exact (valid a).symm.trans
      ((congrArg (fun w => delay (orbit w j)) eq).trans (valid b))

theorem first : Decodes 0 7 := by
  intro a b same
  exact delay_of_agree same

theorem second : Decodes 1 15 :=
  (truncation 1 15).mpr W51.SecondDelayDecode.sufficient

/-- The same k-bit readout applies to the next reset using k+11 initial bits. -/
theorem lift (j k : Nat) (valid : Decodes j k) : Decodes (j+1) (k+11) := by
  intro a b same
  have clock := delay_of_agree (a := a) (b := b) (fun i hi => same i (by omega))
  have time := delay_le a
  have next := reset_precise k a b clock (fun i hi => same i (by omega))
  have result := valid (reset a) (reset b) next
  simpa only [orbit_shift] using result

theorem later (n : Nat) : Decodes (n+1) (15+11*n) := by
  induction n with
  | zero => exact second
  | succ n ih =>
    simpa only [show 15+11*(n+1)=(15+11*n)+11 by omega] using lift (n+1) (15+11*n) ih

theorem exact_third :
    (∃ f : Nat → Nat, ∀ word, f (word%2^26)=delay (orbit word 2)) ∧
    ¬∃ f : Nat → Nat, ∀ word, f (word%2^25)=delay (orbit word 2) := by
  refine ⟨⟨fun w => delay (orbit w 2),?_⟩,no_twenty_five_bit_third_decoder⟩
  exact (truncation 2 26).mp (later 1)

private theorem read_initial (word j : Nat) :
    fromWord word 0 ((j+1 : Nat) : Int)=word.testBit j := by
  have coordinate := W51.DriverExtension.east_value
    (W51.ShieldLightRay.black (fun p => word.testBit (p-1))) 0 (j+1)
  simpa [fromWord,W51.ShieldLightRay.black] using coordinate

def thirdWait (s : Nat → Int → Bool) : Nat := delay (sample s (arrival s 0 0 2) 4)

private theorem read_third (word : Nat) (small : word<2^29) :
    thirdWait (fromWord word)=delay (orbit word 2) := by
  have eq := physical_delays 2 (fromWord word) (evolves _) 0 0
    (fun t _ => black_wall _ t) 2 (Nat.le_refl _)
  rw [initial_profile,Nat.mod_eq_of_lt small] at eq
  exact eq.symm

/-- Two actual black-wall trajectories agree on the first 25 initial
eastern cells and have third waits 8 and 4. -/
theorem physical_separation : ∃ s t : Nat → Int → Bool, Evolves s ∧ Evolves t ∧
    (∀ u, s u 0=true ∧ t u 0=true) ∧
    (∀ j : Nat, j<25 → s 0 ((j+1 : Nat) : Int)=t 0 ((j+1 : Nat) : Int)) ∧
    thirdWait s=8 ∧ thirdWait t=4 := by
  refine ⟨fromWord 2396485,fromWord 35950917,evolves _,evolves _,
    fun u => ⟨black_wall _ u,black_wall _ u⟩,?_,?_,?_⟩
  · intro j hj
    rw [read_initial,read_initial]
    exact agree_of_mod (k := 25) (by decide) j hj
  · exact (read_third _ (by decide)).trans (by decide +kernel)
  · exact (read_third _ (by decide)).trans (by decide +kernel)

#print axioms Decodes
#print axioms truncation
#print axioms first
#print axioms second
#print axioms lift
#print axioms later
#print axioms exact_third
#print axioms physical_separation
end W51.DelayObservation
