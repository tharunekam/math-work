import W51ShieldWitness
import W51SevenHistory

/-! Realize the deadline counterexample as a genuine finite-support
two-sided Rule 30 trajectory. The packed origin moves one site west
on every tick, so no part of the evolving support is discarded. -/

namespace W51.ShieldWitnessPhysical
open W51.ShieldWitness W51.SevenHistory

def pixel (w : Nat) (i : Int) : Bool := if i<0 then false else w.testBit i.toNat

def diagram (t : Nat) (c : Int) : Bool := pixel (row t) (c+(t : Int))

private theorem pixel_next (w : Nat) (i : Int) :
    pixel (next w) i=xor (pixel w (i-2)) (pixel w (i-1) || pixel w i) := by
  by_cases negative : i<0
  · simp [pixel,negative,show i-1<0 by omega,show i-2<0 by omega]
  by_cases zero : i=0
  · subst i
    simp [pixel,next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases one : i=1
  · subst i
    simp [pixel,next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  have two : 2≤i.toNat := by omega
  have cast1 : (i-1).toNat=i.toNat-1 := by omega
  have cast2 : (i-2).toNat=i.toNat-2 := by omega
  simp only [pixel,if_neg negative,if_neg (show ¬i-1<0 by omega),if_neg (show ¬i-2<0 by omega),
    next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,cast1,cast2,
    decide_eq_true two,decide_eq_true (show 1≤i.toNat by omega),Bool.true_and]

theorem evolves_of_rows (v : Nat → Nat) (advance : ∀ t, v (t+1)=next (v t)) :
    Evolves (fun t c => pixel (v t) (c+(t : Int))) := by
  intro t c
  simp only [advance]
  change pixel (next (v t)) (c+((t+1 : Nat) : Int))=
    xor (pixel (v t) (c-1+(t : Int))) (pixel (v t) (c+(t : Int)) || pixel (v t) (c+1+(t : Int)))
  rw [pixel_next,
    show c+((t+1 : Nat) : Int)-2=c-1+(t : Int) by omega,
    show c+((t+1 : Nat) : Int)-1=c+(t : Int) by omega,
    show c+((t+1 : Nat) : Int)=c+1+(t : Int) by omega]

theorem evolves : Evolves diagram := evolves_of_rows row (fun _ => rfl)

theorem finite_start (c : Int) (outside : c<0 ∨ 61≤c) : diagram 0 c=false := by
  simp only [diagram,row,Int.natCast_zero,Int.add_zero]
  rcases outside with negative | large
  · simp only [pixel,if_pos negative]
  · have clipped : initial >>> 61=0 := by decide +kernel
    have bit := congrArg (fun x : Nat => x.testBit (c.toNat-61)) clipped
    rw [Nat.testBit_shiftRight,show 61+(c.toNat-61)=c.toNat by omega] at bit
    simpa [pixel,show ¬c<0 by omega] using bit

theorem center_stays_black : ∀ t : Fin 44, diagram t.val 44=true := by
  intro t
  simpa only [diagram,pixel,if_neg (show ¬(44 : Int)+(t.val : Int)<0 by omega),
    show ((44 : Int)+(t.val : Int)).toNat=44+t.val by omega] using center_black t

theorem ninth_before_deadline : diagram 43 53=true := by decide +kernel

theorem ninth_at_deadline : diagram 44 53=false := by decide +kernel

theorem sharp_finite_example : Evolves diagram ∧
    (∀ c, c<0 ∨ 61≤c → diagram 0 c=false) ∧
    (∀ t : Fin 44, diagram t.val 44=true) ∧ diagram 43 53=true :=
  ⟨evolves,finite_start,center_stays_black,ninth_before_deadline⟩

#print axioms evolves_of_rows
#print axioms evolves
#print axioms finite_start
#print axioms center_stays_black
#print axioms ninth_before_deadline
#print axioms ninth_at_deadline
#print axioms sharp_finite_example
end W51.ShieldWitnessPhysical
