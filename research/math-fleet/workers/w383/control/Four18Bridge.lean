import Four18Core
import HalfLineControl

namespace Four18
open ControlledRule30

def pack (r : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*pack (fun i => r (i+1)) n + bitNat (r 0)

theorem bitNat_bound (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide

theorem pack_lt (r : Nat → Bool) (n : Nat) : pack r n < 2^n := by
  induction n generalizing r with
  | zero => decide
  | succ n ih =>
    have h := ih (fun i => r (i+1))
    have h0 := bitNat_bound (r 0)
    simp only [pack, Nat.pow_succ]
    omega

theorem pack_bit (r : Nat → Bool) (n i : Nat) :
    (pack r n).testBit i = if i < n then r i else false := by
  induction n generalizing r i with
  | zero => simp [pack]
  | succ n ih =>
    have hb := bitNat_bound (r 0)
    cases i with
    | zero =>
      simp only [pack, Nat.testBit_zero, Nat.zero_lt_succ, if_true]
      cases h : r 0 <;> simp [bitNat]
    | succ i =>
      rw [pack, Nat.testBit_add_one]
      have hq : (2 * pack (fun j => r (j+1)) n + bitNat (r 0))/2 =
          pack (fun j => r (j+1)) n := by omega
      rw [hq, ih]
      simp

theorem pack_append (r : Nat → Bool) (n : Nat) :
    pack r (n+1) = pack r n + 2^n * bitNat (r n) := by
  induction n generalizing r with
  | zero => simp [pack]
  | succ n ih =>
    change 2*pack (fun i => r (i+1)) (n+1)+bitNat (r 0) =
      (2*pack (fun i => r (i+1)) n+bitNat (r 0)) + 2^(n+1)*bitNat (r (n+1))
    rw [ih, Nat.pow_succ]
    cases h : r (n+1) <;> simp [bitNat] <;> omega

def extended (l : Bool) (r : Nat → Bool) : Nat → Bool
  | 0 => l
  | i+1 => r i

def updated (l : Bool) (r : Nat → Bool) (i : Nat) : Bool :=
  rule (extended l r i) (r i) (r (i+1))

theorem next_pack (l : Bool) (r : Nat → Bool) :
    pack (updated l r) 18 = next (pack r 18) l (r 18) := by
  have hd : 2*pack r 18 + bitNat l + 524288*bitNat (r 18) =
      pack (extended l r) 20 := by
    change _ = 2*pack r 19 + bitNat l
    rw [show 19=18+1 from rfl, pack_append]
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  change (pack (updated l r) 18).testBit i =
    (((2*pack r 18+bitNat l+524288*bitNat (r 18)) ^^^
       (((2*pack r 18+bitNat l+524288*bitNat (r 18)) >>> 1) |||
        ((2*pack r 18+bitNat l+524288*bitNat (r 18)) >>> 2))) % 2^18).testBit i
  rw [hd]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    pack_bit]
  by_cases h : i < 18
  · have h0 : i < 20 := by omega
    have h1 : 1+i < 20 := by omega
    have h2 : 2+i < 20 := by omega
    simp only [h,h0,h1,h2,if_true,decide_true,Bool.true_and]
    change xor (extended l r i) (r i || r (i+1)) =
      xor (extended l r i) (extended l r (1+i) || extended l r (2+i))
    rw [show 1+i=i+1 by omega, show 2+i=(i+1)+1 by omega]
    rfl
  · simp [h]

def control (p : Nat → Nat) (r : Nat → Bool) : Bool :=
  decide (p (next (pack r 18) true (r 18)) < p (next (pack r 18) false (r 18)))

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def white (b : Bool) : Nat := if b then 0 else 1
def rowCost (r : Nat → Bool) := white (r 0)+white (r 1)+white (r 2)+white (r 3)
theorem cost_pack (r : Nat → Bool) : mass (pack r 18) = rowCost r := by
  simp [mass,pack_bit,rowCost,white]

theorem localControl (p : Nat → Nat) (cover : Region p 0 262144) (r : Nat → Bool) :
    p (pack (updated (control p r) r) 18) + 33*rowCost r ≤ p (pack r 18)+52 := by
  have hn : pack r 18 < 262144 := pack_lt r 18
  have h := of_decide_eq_true (cover _ (Nat.zero_le _) hn (r 18))
  change min (p (next (pack r 18) false (r 18))) (p (next (pack r 18) true (r 18))) +
    33*mass (pack r 18) ≤ p (pack r 18)+52 at h
  rw [cost_pack] at h
  rw [next_pack]
  by_cases he : p (next (pack r 18) true (r 18)) < p (next (pack r 18) false (r 18))
  · simp only [control,he,decide_true]
    rw [Nat.min_eq_right (Nat.le_of_lt he)] at h
    exact h
  · simp only [control,he,decide_false]
    rw [Nat.min_eq_left (Nat.le_of_not_lt he)] at h
    exact h

theorem actualStep (p : Nat → Nat) (cover : Region p 0 262144) (seed : Nat → Bool) (t : Nat) :
    p (pack (controlled (control p) seed (t+1)) 18) + 33*rowCost (controlled (control p) seed t) ≤
       p (pack (controlled (control p) seed t) 18)+52 := by
  let r := controlled (control p) seed t
  have e : controlled (control p) seed (t+1) = updated (control p r) r := by
    funext i; cases i <;> rfl
  rw [e]
  exact localControl p cover r

theorem cumulative (p : Nat → Nat) (cover : Region p 0 262144) (seed : Nat → Bool) (n : Nat) :
    p (pack (controlled (control p) seed n) 18)+33*total (fun t=>rowCost (controlled (control p) seed t)) n ≤
    p (pack seed 18)+52*n := by
  induction n with
  | zero => simp [total,controlled]
  | succ n ih =>
    have h := actualStep p cover seed n
    simp only [total]
    omega

theorem genuine (p : Nat → Nat) (cover : Region p 0 262144) (cap : ∀s, p s≤230)
    (seed : Nat → Bool) : ∃ x : Nat → Int → Bool,
      (∀t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1))) ∧
      (∀j : Nat, x 0 (j:Int) = seed j) ∧
      ∀ n, 33*total (fun t=>white (x t 0)+white (x t 1)+white (x t 2)+white (x t 3)) n ≤ 52*n+230 := by
  refine ⟨whole (controlled (control p) seed),controlled_whole_update _ _,?_,?_⟩
  · intro j; rfl
  · intro n
    change 33*total (fun t=>rowCost (controlled (control p) seed t)) n ≤ 52*n+230
    have e := cumulative p cover seed n
    have b := cap (pack seed 18)
    omega

end Four18
#print axioms Four18.next_pack
#print axioms Four18.actualStep
#print axioms Four18.genuine
