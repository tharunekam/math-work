prelude
import PhysicalClockPrograms
import BinaryPermutation
import PureLegalPermutation

namespace Rule30PhysicalStrip

open Rule30Control (legalPerm legalPerm_closed legalPerm_triangular)
open Rule30BinaryTower (Closed FiniteMap Phase)
open Rule30Idle (Bits iter triangular_period)

theorem repeat_program {w T : Nat} {f : Bits w → Bits w} (prog : attainable w T f) :
    ∀ n, attainable w (n*T) (iter f n)
  | 0 => by
    rw [Nat.zero_mul]
    exact ⟨fun _ => false,fun _ => false,fun _ => rfl⟩
  | n+1 => by
    rw [Nat.succ_mul]
    exact attainable_comp (f:=iter f n) (g:=f) (repeat_program prog n) prog

def parityBit (n : Nat) : Bool := decide (n%2=1)

private theorem parity_add (m n : Nat) : parityBit (m+n)=Bool.xor (parityBit m) (parityBit n) := by
  have ma : m%2=0 ∨ m%2=1 := by omega
  have na : n%2=0 ∨ n%2=1 := by omega
  rcases ma with ma|ma <;> rcases na with na|na <;> simp [parityBit,Nat.add_mod,ma,na]

private theorem parity_odd_product (a n : Nat) (ha : a%2=1) : parityBit (a*n)=parityBit n := by
  simp [parityBit,Nat.mul_mod,ha]

def attainedSigned (w M : Nat) (g : FiniteMap (Bits w) × Phase) : Prop :=
  legalPerm w g.1 ∧ ∃ n, attainable w (n*M) g.1.forward ∧ g.2.bit=parityBit n

private theorem inverse_as_forward (w : Nat) (p : FiniteMap (Bits w)) (hp : legalPerm w p) :
    iter p.forward (2^(w+1)-1) = p.backward := by
  funext x
  have cycle : iter p.forward (2^(w+1)) x=x := by
    rw [Nat.pow_succ,Nat.mul_two,Rule30Idle.iter_add,
      triangular_period w _ (legalPerm_triangular w p hp),
      triangular_period w _ (legalPerm_triangular w p hp)]
  have pos : 0<2^(w+1) := Nat.pow_pos (by decide)
  have next : 2^(w+1)-1+1=2^(w+1) := by omega
  have right : p.forward (iter p.forward (2^(w+1)-1) x)=x := by
    change iter p.forward (2^(w+1)-1+1) x=x
    rw [next,cycle]
  exact (p.left _).symm.trans (congrArg p.backward right)

/-- Positive physical concatenations already form a subgroup. To invert a
program, repeat it an odd number of times using its dyadic period. -/
theorem attained_signed_closed (w M : Nat) : Closed (attainedSigned w M) where
  unit := by
    refine ⟨(legalPerm_closed w).unit,0,?_,rfl⟩
    rw [Nat.zero_mul]
    exact ⟨fun _ => false,fun _ => false,fun _ => rfl⟩
  mul := by
    rintro g h ⟨hg,n,gn,ge⟩ ⟨hh,m,hm,he⟩
    refine ⟨(legalPerm_closed w).mul hg hh,m+n,?_,?_⟩
    · rw [Nat.add_mul]
      exact attainable_comp (f:=h.1.forward) (g:=g.1.forward) hm gn
    · change Bool.xor g.2.bit h.2.bit=_
      rw [ge,he,Nat.add_comm,parity_add]
  inv := by
    rintro g ⟨hg,n,prog,phase⟩
    let k := 2^(w+1)-1
    have bound : 0<2^w := Nat.pow_pos (by decide)
    have odd : k%2=1 := by dsimp [k]; rw [Nat.pow_succ]; omega
    refine ⟨(legalPerm_closed w).inv hg,k*n,?_,?_⟩
    · rw [Nat.mul_assoc]
      have rep := repeat_program prog k
      change attainable w (k*(n*M)) g.1.backward
      rw [←inverse_as_forward w g.1 hg]
      exact rep
    · change g.2.bit=_
      rw [phase,parity_odd_product _ _ odd]

#print axioms repeat_program
#print axioms attained_signed_closed

end Rule30PhysicalStrip
