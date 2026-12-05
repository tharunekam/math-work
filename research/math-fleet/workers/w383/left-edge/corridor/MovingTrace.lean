import Init

/-! A pair of time words prescribed on adjacent moving Rule 30 diagonals determines
the entire left half of the initial row and allows arbitrary initial data to the right. -/

namespace Rule30MovingTrace

def evolve (seed : Int → Bool) : Nat → Int → Bool
  | 0 => seed
  | t+1 => fun i => xor (evolve seed t (i-2)) (evolve seed t (i-1) || evolve seed t i)

def back (u v : Nat → Bool) : Nat → Nat → Bool
  | 0 => u
  | 1 => v
  | n+2 => fun t => xor (back u v n (t+1)) (back u v (n+1) t || back u v n t)

def realize (u v : Nat → Bool) (right : Int → Bool) (i : Int) : Bool :=
  if i≤0 then back u v (-i).toNat 0 else right i

theorem inverse_xor (a b : Bool) : xor (xor a b) b=a := by
  cases a <;> cases b <;> rfl

/-- At every time, all reconstructed left words agree with one actual evolution. -/
theorem realize_left (u v : Nat → Bool) (right : Int → Bool) (t n : Nat) :
    evolve (realize u v right) t (-(n:Int))=back u v n t := by
  induction t generalizing n with
  | zero => simp [evolve,realize,show -(n:Int)≤0 by omega]
  | succ t ih =>
    change xor (evolve (realize u v right) t (-(n:Int)-2))
      (evolve (realize u v right) t (-(n:Int)-1) || evolve (realize u v right) t (-(n:Int)))=_
    rw [show -(n:Int)-2= -((n+2:Nat):Int) by omega,
        show -(n:Int)-1= -((n+1:Nat):Int) by omega,ih,ih,ih]
    exact inverse_xor _ _

/-- The two rightmost temporal columns of the reconstruction are exactly the given signals. -/
theorem realize_pair (u v : Nat → Bool) (right : Int → Bool) (t : Nat) :
    evolve (realize u v right) t 0=u t ∧ evolve (realize u v right) t (-1)=v t :=
  ⟨realize_left u v right t 0,realize_left u v right t 1⟩

theorem realize_positive (u v : Nat → Bool) (right : Int → Bool) (i : Int) (hi : 0<i) :
    realize u v right i=right i := by
  simp only [realize,if_neg (show ¬i≤0 by omega)]

/-- Moving from the edge frame to the laboratory frame recovers the registered Rule 30 update. -/
def laboratory (seed : Int → Bool) (t : Nat) (j : Int) : Bool := evolve seed t (j+(t:Int))

theorem laboratory_step (seed : Int → Bool) (t : Nat) (j : Int) :
    laboratory seed (t+1) j=xor (laboratory seed t (j-1))
      (laboratory seed t j || laboratory seed t (j+1)) := by
  unfold laboratory
  change xor (evolve seed t (j+((t+1:Nat):Int)-2))
    (evolve seed t (j+((t+1:Nat):Int)-1) || evolve seed t (j+((t+1:Nat):Int)))=_
  rw [show j+((t+1:Nat):Int)-2=j-1+(t:Int) by omega,
    show j+((t+1:Nat):Int)-1=j+(t:Int) by omega,
    show j+((t+1:Nat):Int)=j+1+(t:Int) by omega]

/-- Each pair of co-moving signals can be realized on the full integer lattice. -/
theorem global_pair (u v : Nat → Bool) (right : Int → Bool) :
    ∃x : Nat → Int → Bool,
      (∀t j, x (t+1) j=xor (x t (j-1)) (x t j || x t (j+1))) ∧
      (∀i, 0<i → x 0 i=right i) ∧
      (∀t, x t (-(t:Int))=u t ∧ x t (-1-(t:Int))=v t) := by
  refine ⟨laboratory (realize u v right),laboratory_step _,?_,?_⟩
  · intro i hi
    change realize u v right (i+0)=_
    rw [show i+0=i by omega]
    exact realize_positive u v right i hi
  · intro t
    unfold laboratory
    rw [show -(t:Int)+(t:Int)=0 by omega,show -1-(t:Int)+(t:Int) = -1 by omega]
    exact realize_pair u v right t

end Rule30MovingTrace
#print axioms Rule30MovingTrace.realize_left
#print axioms Rule30MovingTrace.realize_pair
#print axioms Rule30MovingTrace.realize_positive
#print axioms Rule30MovingTrace.laboratory_step
#print axioms Rule30MovingTrace.global_pair
