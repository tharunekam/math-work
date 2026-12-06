import W51ShieldWitnessPhysical

/-! A concrete finite-prefix obstruction after 35 black ticks. The two
finite initial rows agree throughout the western half. Their centers
agree through age 51 and first eastern cells agree from the white endpoint
35 through age 50. The eastern cells differ at age 51. -/

namespace W51.FiniteWaveWitness
open W51.SevenHistory W51.ShieldWitness W51.ShieldWitnessPhysical

def seed (b : Bool) : Nat := if b then 0x1f9e7555555556ea3c000 else 0x1555555556ea3c000

def rows (b : Bool) : Nat → Nat
  | 0 => seed b
  | t+1 => next (rows b t)

def observe (b : Bool) (t : Nat) (c : Int) := pixel (rows b t) (c+(t : Int))

theorem physical (b : Bool) : Evolves (observe b) := evolves_of_rows (rows b) (fun _ => rfl)

theorem finite_start (b : Bool) (c : Int) (outside : c<0 ∨ 81≤c) : observe b 0 c=false := by
  simp only [observe,rows,Int.natCast_zero,Int.add_zero]
  rcases outside with negative | large
  · simp only [pixel,if_pos negative]
  · have zero : ∀ b : Bool, seed b >>> 81=0 := by decide +kernel
    have bit := congrArg (fun n : Nat => n.testBit (c.toNat-81)) (zero b)
    rw [Nat.testBit_shiftRight,show 81+(c.toNat-81)=c.toNat by omega] at bit
    simpa [pixel,show ¬c<0 by omega] using bit

theorem same_initial_west (c : Int) (west : c≤64) : observe false 0 c=observe true 0 c := by
  simp only [observe,rows,Int.natCast_zero,Int.add_zero]
  by_cases negative : c<0
  · simp only [pixel,if_pos negative]
  · have observations : seed false % 2^65=seed true % 2^65 := by decide +kernel
    have bit := congrArg (fun n : Nat => n.testBit c.toNat) observations
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show c.toNat<65 by omega),Bool.true_and] at bit
    simpa only [pixel,if_neg negative] using bit

theorem black_prefix : ∀ b : Bool, ∀ t : Fin 35, observe b t.val 64=true := by decide +kernel

theorem identical_centers : ∀ t : Fin 52, observe false t.val 64=observe true t.val 64 := by decide +kernel

theorem white_endpoint : observe false 35 64=false ∧ observe true 35 64=false := by decide +kernel

theorem initial_eastern_agreement : ∀ j : Fin 16, observe false (35+j.val) 65=observe true (35+j.val) 65 := by decide +kernel

theorem east_discrepancy : observe false 51 65=false ∧ observe true 51 65=true := by decide +kernel

theorem next_center_discrepancy : observe false 52 64=false ∧ observe true 52 64=true := by decide +kernel

#print axioms physical
#print axioms finite_start
#print axioms same_initial_west
#print axioms black_prefix
#print axioms identical_centers
#print axioms white_endpoint
#print axioms initial_eastern_agreement
#print axioms east_discrepancy
#print axioms next_center_discrepancy
end W51.FiniteWaveWitness
