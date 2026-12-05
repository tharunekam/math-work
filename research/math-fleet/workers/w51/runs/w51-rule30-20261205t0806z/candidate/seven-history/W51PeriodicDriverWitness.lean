import W51CommonDriverWitness

/-! The sharp sixteen-reading witness after a thirty-five-tick black run
can share a genuinely periodic center for every period at least fifty-one.
The western initial data are unrestricted and come from the standard
left-permutivity extension. -/

namespace W51.PeriodicDriverWitness
open W51.SevenHistory W51.DriverExtension W51.CommonDriverWitness

def driver (P t : Nat) : Bool := word.testBit (t%P)

def row (P initial : Nat) : Nat → Nat
  | 0 => initial
  | t+1 =>
    let x := row P initial t
    (2*x+(driver P t).toNat) ^^^ (x ||| (x >>> 1))

def halfLine (P initial t : Nat) : Nat → Bool
  | 0 => driver P t
  | j+1 => (row P initial t).testBit j

private theorem low (x : Nat) (b : Bool) :
    (2*x+b.toNat).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [Bool.toNat,Nat.add_mod]

private theorem higher (x : Nat) (b : Bool) (j : Nat) :
    (2*x+b.toNat).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have divided : (2*x+b.toNat)/2=x := by
    cases b with
    | false => change (2*x+0)/2=x; omega
    | true => change (2*x+1)/2=x; omega
  rw [divided]

theorem halfLine_step (P initial : Nat) :
    ∀ t j, halfLine P initial (t+1) (j+1)=
      xor (halfLine P initial t j) (halfLine P initial t (j+1) || halfLine P initial t (j+2)) := by
  intro t j
  let x := row P initial t
  cases j with
  | zero =>
    change ((2*x+(driver P t).toNat) ^^^ (x ||| (x >>> 1))).testBit 0=
      xor (driver P t) (x.testBit 0 || x.testBit 1)
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,low]
  | succ j =>
    change ((2*x+(driver P t).toNat) ^^^ (x ||| (x >>> 1))).testBit (j+1)=
      xor (x.testBit j) (x.testBit (j+1) || x.testBit (j+2))
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,higher]
    rw [show 1+(j+1)=j+2 by omega]

theorem row_prefix (P initial t : Nat) (early : t≤P) :
    row P initial t=east word initial t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((2*row P initial t+(driver P t).toNat) ^^^
      (row P initial t ||| (row P initial t >>> 1)))=
      ((2*east word initial t+(word.testBit t).toNat) ^^^
      (east word initial t ||| (east word initial t >>> 1)))
    rw [ih (by omega),driver,Nat.mod_eq_of_lt (show t<P by omega)]

def periodicDiagram (P : Nat) (b : Bool) := full (halfLine P (initial b))

theorem physical (P : Nat) (b : Bool) : Evolves (periodicDiagram P b) :=
  evolves _ (halfLine_step P (initial b))

theorem center (P t : Nat) (b : Bool) : periodicDiagram P b t 0=driver P t :=
  east_value _ t 0

theorem clock (P t : Nat) (b : Bool) :
    periodicDiagram P b (t+P) 0=periodicDiagram P b t 0 := by
  rw [center,center]
  simp [driver,Nat.add_mod_right]

theorem positive_agrees (P t j : Nat) (b : Bool) (early : t≤P) :
    periodicDiagram P b t ((j+1 : Nat) : Int)=diagram b t ((j+1 : Nat) : Int) := by
  unfold periodicDiagram diagram
  rw [east_value,east_value]
  change (row P (initial b) t).testBit j=(east word (initial b) t).testBit j
  rw [row_prefix P (initial b) t early]

/-- Periodicity of the shared driver preserves the sharp finite horizon
for this unrestricted class of two-sided physical trajectories. -/
theorem sharp_periodic_horizon (P : Nat) (longPeriod : 51≤P) :
    ∃ s v : Nat → Int → Bool, Evolves s ∧ Evolves v ∧
      (∀ t, s t 0=v t 0) ∧ (∀ t, s (t+P) 0=s t 0) ∧
      (∀ t, t<35 → s t 0=true) ∧ s 35 0=false ∧
      (∀ j : Fin 16, s (35+j.val) 1=v (35+j.val) 1) ∧ s 51 1≠v 51 1 := by
  refine ⟨periodicDiagram P false,periodicDiagram P true,physical P false,physical P true,
    ?_,fun t => clock P t false,?_,?_,?_,?_⟩
  · intro t
    rw [center,center]
  · intro t ht
    rw [center,driver,Nat.mod_eq_of_lt (show t<P by omega)]
    exact center_prefix ⟨t,ht⟩
  · rw [center,driver,Nat.mod_eq_of_lt (show 35<P by omega)]
    exact white_endpoint
  · intro j
    have bound := j.isLt
    exact (positive_agrees P (35+j.val) 0 false (by omega)).trans
      ((eastern_agreement j).trans (positive_agrees P (35+j.val) 0 true (by omega)).symm)
  · intro same
    apply eastern_difference
    exact (positive_agrees P 51 0 false longPeriod).symm.trans
      (same.trans (positive_agrees P 51 0 true longPeriod))

#print axioms driver
#print axioms halfLine_step
#print axioms row_prefix
#print axioms physical
#print axioms center
#print axioms clock
#print axioms positive_agrees
#print axioms sharp_periodic_horizon
end W51.PeriodicDriverWitness
