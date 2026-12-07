prelude
import Init.Data.Nat.Bitwise.Lemmas
import PairTransfer

namespace Rule30WitnessTorus
open Rule30SharpFlipTransfer (Orbit Law bit tick flips)
open Rule30PairTransfer (pairs)

/-- Each 155-site period has two guard bits, the last and first symbol. -/
private def word : Nat → Nat
  | 0 => 0x15efab602ce35fb173aac3d34f577d8a36b71e92
  | 1 => 0x1420a9306735409b1caa645d715104db5291a2fe
  | 2 => 0x1671afd8b9d561e9a7abbec51b5b8f495efab602
  | 3 => 0x139aa04d8e55322eb8a8826da948d17f420a9306
  | 4 => 0x1ceab0f4d3d5df628dadc7a4af7d5b01671afd8b
  | 5 => 0x72a99175c544136d4a468bfa105498339aa04d8
  | 6 => 0x9eaefb146d6e3d257bead80b38d7ec5ceab0f4d
  | 7 => 0xe2a209b6a52345fd082a4c19cd5026c72a99175
  | 8 => 0x36b71e92bdf56c059c6bf62e75587a69eaefb14
  | 9 => 0x15291a2fe8415260ce6a81363954c8bae2a209b6
  | _ => 0

private def certificate (r s : Nat) : Prop :=
  ((s >>> 1) % 2^155 = (r ^^^ ((r >>> 1) ||| (r >>> 2))) % 2^155) ∧
    r.testBit 0=r.testBit 155 ∧ r.testBit 156=r.testBit 1

private theorem table (i : Nat) (hi : i<10) : certificate (word i) (word ((i+1)%10)) := by
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h|h <;> subst i <;> unfold certificate <;> decide

def wave (t : Nat) (z : Int) : Bool := (word (t%10)).testBit (1+(z%155).toNat)

theorem wave_law : Law wave := by
  intro t z
  let j:=(z%155).toNat
  let r:=word (t%10)
  let s:=word ((t+1)%10)
  have cert : certificate r s := by
    dsimp [r,s]
    rw [show (t+1)%10=(t%10+1)%10 by omega]
    exact table _ (by omega)
  have bound : j<155 := by dsimp [j]; omega
  have active:=congrArg (fun v : Nat=>v.testBit j) cert.1
  simp only [Nat.testBit_mod_two_pow,decide_eq_true bound,Bool.true_and,Nat.testBit_shiftRight,
    Nat.testBit_xor,Nat.testBit_or] at active
  have west : r.testBit j = r.testBit (1+((z-1)%155).toNat) := by
    by_cases first : j=0
    · rw [first,show 1+((z-1)%155).toNat=155 by dsimp [j] at first; omega]
      exact cert.2.1
    · rw [show 1+((z-1)%155).toNat=j by dsimp [j] at *; omega]
  have east : r.testBit (2+j) = r.testBit (1+((z+1)%155).toNat) := by
    by_cases last : j=154
    · rw [last,show 1+((z+1)%155).toNat=1 by dsimp [j] at last; omega]
      exact cert.2.2
    · rw [show 1+((z+1)%155).toNat=2+j by dsimp [j] at *; omega]
  rw [west,east] at active
  exact active

private theorem split (x : Orbit) (a : Nat) (z : Int) (n m : Nat) :
    flips x a z (n+m)=flips x a z n+flips x (a+n) z m := by
  induction m with
  | zero => simp [flips]
  | succ m ih =>
    change flips x a z (n+m) + bit (x (a+(n+m)) z ^^ x (a+(n+m)+1) z) =
      flips x a z n+(flips x (a+n) z m + bit (x ((a+n)+m) z ^^ x ((a+n)+m+1) z))
    rw [ih,←Nat.add_assoc a n m]
    exact Nat.add_assoc _ _ _

private theorem whole_period (z : Int) (m : Nat) : flips wave 0 z (10*m)=m*flips wave 0 z 10 := by
  have shift (k t : Nat) : wave (10*k+t) z=wave t z := by
    unfold wave
    rw [show (10*k+t)%10=t%10 by omega]
  have start (k n : Nat) : flips wave (10*k) z n=flips wave 0 z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [flips,ih,Nat.zero_add]
      rw [shift k n,show 10*k+n+1=10*k+(n+1) by omega,shift k (n+1)]
  induction m with
  | zero => simp [flips]
  | succ m ih => rw [Nat.mul_succ,split,Nat.zero_add,start,ih,Nat.succ_mul]

/-- Simultaneous realization of the leading coefficients at distances 1, 3, and 6. -/
theorem four_flip_counts (m : Nat) :
    flips wave 0 0 (10*m)=2*m ∧ flips wave 0 (-1) (10*m)=4*m ∧
    flips wave 0 (-3) (10*m)=6*m ∧ flips wave 0 (-6) (10*m)=10*m := by
  have f0 : flips wave 0 0 10=2 := by decide
  have f1 : flips wave 0 (-1) 10=4 := by decide
  have f3 : flips wave 0 (-3) 10=6 := by decide
  have f6 : flips wave 0 (-6) 10=10 := by decide
  simp only [whole_period,f0,f1,f3,f6]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _,Nat.mul_comm _ _,Nat.mul_comm _ _⟩

end Rule30WitnessTorus
#print axioms Rule30WitnessTorus.wave_law
#print axioms Rule30WitnessTorus.four_flip_counts
