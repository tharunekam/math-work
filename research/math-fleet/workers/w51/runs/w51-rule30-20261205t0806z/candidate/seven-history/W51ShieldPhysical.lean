import W51ShieldRank
import W51SevenHistory

/-! The finite strip has an arbitrary outside input at each tick, so its
certified deadline transfers to every genuine Rule 30 space-time diagram. -/

namespace W51.ShieldPhysical
open W51.ShieldRank W51.SevenHistory

private theorem one_bit : ∀ i : Fin 18, (1 : Nat).testBit i.val=decide (i.val=0) := by decide +kernel
private theorem far_bit : ∀ b : Bool, ∀ i : Fin 18,
    (b.toNat <<< 17).testBit i.val=(if i.val=17 then b else false) := by decide +kernel

theorem step_bit (w : Nat) (b : Bool) (j : Nat) (hj : j<18) :
    (step w b).testBit j=Bool.xor (if j=0 then true else w.testBit (j-1))
      (w.testBit j || (if j=17 then b else w.testBit (j+1))) := by
  have one := one_bit ⟨j,hj⟩
  have far := far_bit b ⟨j,hj⟩
  change (1 : Nat).testBit j=decide (j=0) at one
  change (b.toNat <<< 17).testBit j=(if j=17 then b else false) at far
  rw [step,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,one,far]
  by_cases z : j=0
  · subst j; simp
  by_cases edge : j=17
  · subst j; simp
  have pos : 1≤j := by omega
  have small : j<17 := by omega
  simp [z,edge,pos,small,Nat.add_comm]

theorem ten_of_certificate (rank : Nat → Nat)
    (check : ∀ w, w<2^18 → lawful rank w=true)
    (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ t, t<44 → s (A+t) c=true)
    (i : Nat) (hi : i<10) : s (A+44) (c+((i+1 : Nat) : Int))=(682 : Nat).testBit i := by
  let start (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let w := pack start 18 0
  let far (t : Nat) := s (A+t) (c+19)
  have stores (t : Nat) (ht : t≤44) (j : Nat) (hj : j<18) :
      (orbit w far t).testBit j=s (A+t) (c+((j+1 : Nat) : Int)) := by
    induction t generalizing j with
    | zero =>
      simpa only [w,orbit,start,Nat.zero_add,Nat.add_zero] using packed_value start 18 0 j hj
    | succ t ih =>
      rw [orbit,step_bit _ _ j hj,show A+(t+1)=(A+t)+1 by omega,update]
      congr 1
      · by_cases z : j=0
        · subst j
          change true=s (A+t) (c+(((0+1 : Nat) : Int))-1)
          rw [show c+(((0+1 : Nat) : Int))-1=c by omega,black t (by omega)]
        · rw [if_neg z,ih (by omega) (j-1) (by omega)]
          congr 1 <;> omega
      · rw [ih (by omega) j hj]
        congr 1
        by_cases z : j=17
        · subst j
          change s (A+t) (c+19)=s (A+t) (c+(((17+1 : Nat) : Int))+1)
          exact congrArg (s (A+t)) (by omega)
        · rw [if_neg z,ih (by omega) (j+1) (by omega)]
          congr 1 <;> omega
  have bound : w<2^18 := packed_bound start 18 0
  have ending := of_decide_eq_true (settles rank check w bound far 44 (by decide))
  change orbit w far 44 % 2^10 = 682 at ending
  have bit := congrArg (fun x : Nat => x.testBit i) ending
  change (orbit w far 44 % 2^10).testBit i = (682 : Nat).testBit i at bit
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,stores 44 (by decide) i (by omega)] at bit
  exact bit

#print axioms step_bit
#print axioms ten_of_certificate
end W51.ShieldPhysical
