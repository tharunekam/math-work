import W51ResetPathExact
import W51DriverExtension
import W51ShieldLightRay

/-! Every finite packed eastern profile is physically realizable under
a permanently black wall. Short projected waiting records also witness
the necessity of particular eastern observations. -/
namespace W51.ResetPathWitness
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.ResetPathExact W51.ShieldLightRay

def fromWord (word : Nat) : Nat → Int → Bool :=
  W51.DriverExtension.full (black (fun p => word.testBit (p-1)))

theorem evolves (word : Nat) : Evolves (fromWord word) :=
  W51.DriverExtension.evolves _ (black_step _)

theorem black_wall (word t : Nat) : fromWord word t 0=true :=
  (W51.DriverExtension.east_value _ t 0).trans (black_zero _ t)

theorem initial_profile (word n : Nat) :
    initialProfile (fromWord word) 0 0 n=word%2^(7+11*n) := by
  let k := 7+11*n
  change snapshot k (fromWord word) 0 0%2^k=word%2^k
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases inside : j<k
  · simp only [decide_eq_true inside,Bool.true_and,snapshot]
    rw [packed_value _ (k+11) 0 j (by omega)]
    have coordinate := W51.DriverExtension.east_value
      (black (fun p => word.testBit (p-1))) 0 (j+1)
    simpa [fromWord,black] using coordinate
  · simp [inside]

/-- Any finite word supplies a genuine two-sided trajectory realizing its
whole reset record. The boundary condition is imposed at the origin. -/
theorem realization (n word : Nat) (small : word<2^(7+11*n)) :
    ∃ s : Nat → Int → Bool, Evolves s ∧ (∀ t, s t 0=true) ∧
      ∀ j, j≤n → delay (sample s (arrival s 0 0 j) (2*(j : Int)))=delay (orbit word j) := by
  refine ⟨fromWord word,evolves word,black_wall word,?_⟩
  intro j hj
  have read := physical_delays n (fromWord word) (evolves word) 0 0
    (fun t _ => black_wall word t) j hj
  rw [initial_profile,Nat.mod_eq_of_lt small,Int.zero_add] at read
  exact read.symm

theorem attained_three : ∃ s : Nat → Int → Bool, Evolves s ∧
    (∀ t, s t 0=true) ∧ arrival s 0 0 3=27 := by
  refine ⟨fromWord 263589,evolves _,black_wall _,?_⟩
  have eq := physical_arrival 2 (fromWord 263589) (evolves _) 0 0
    (fun t _ => black_wall _ t)
  rw [initial_profile] at eq
  exact eq.trans (by decide +kernel)

theorem no_fourteen_bit_second_decoder :
    ¬∃ f : Nat → Nat, ∀ word, f (word%2^14)=delay (orbit word 1) := by
  rintro ⟨f,all⟩
  have first := all 403
  have second := all 16787
  change f 403=4 at first
  change f 403=8 at second
  omega

theorem no_twenty_five_bit_third_decoder :
    ¬∃ f : Nat → Nat, ∀ word, f (word%2^25)=delay (orbit word 2) := by
  rintro ⟨f,all⟩
  have first := all 2396485
  have second := all 35950917
  change f 2396485=8 at first
  change f 2396485=4 at second
  omega

#print axioms fromWord
#print axioms evolves
#print axioms black_wall
#print axioms initial_profile
#print axioms realization
#print axioms attained_three
#print axioms no_fourteen_bit_second_decoder
#print axioms no_twenty_five_bit_third_decoder
end W51.ResetPathWitness
