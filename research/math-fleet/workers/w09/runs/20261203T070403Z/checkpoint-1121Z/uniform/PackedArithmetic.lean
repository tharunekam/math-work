import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MO121687.Radix

open Finset

/-- Low digit first, including explicit trailing zero slots. -/
def enc (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+B*enc B n (fun i => f (i+1))

theorem enc_add (B n : ℕ) (f h : ℕ → ℕ) :
    enc B n (fun i => f i+h i) = enc B n f + enc B n h := by
  induction n generalizing f h with
  | zero => simp [enc]
  | succ n ih => simp only [enc,ih,Nat.mul_add]; omega

theorem enc_congr (B n : ℕ) {f h : ℕ → ℕ} (he : ∀ i<n, f i=h i) :
    enc B n f = enc B n h := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih => rw [enc,enc,he 0 (by omega),ih (by intro i hi; exact he (i+1) (by omega))]

theorem enc_sum (B n : ℕ) (f : ℕ → ℕ) :
    enc B n f = ∑ j ∈ range n, f j*B^j := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc,ih,sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [Nat.add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

def digit (B x i : ℕ) := x/B^i%B

theorem digit_enc (B n : ℕ) (hB : 0<B) (f : ℕ → ℕ)
    (hf : ∀ i<n, f i<B) (i : ℕ) (hi : i<n) : digit B (enc B n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [digit,enc,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      have hs := ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) i (by omega)
      simpa only [digit,enc,pow_succ',←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (hf 0 (by omega)),Nat.zero_add] using hs

theorem guard_bit (k n i : ℕ) (hi : i<n) (f : ℕ → ℕ)
    (hf : ∀ i<n,f i<2^(k+1)) :
    (enc (2^(k+1)) n f).testBit (k+(k+1)*i) = (f i).testBit k := by
  have he := digit_enc (2^(k+1)) n (by positivity) f hf i hi
  have hb := congrArg (fun q : ℕ => q.testBit k) he
  rw [Nat.testBit_add]
  simpa only [digit,←pow_mul,Nat.testBit_mod_two_pow,
    show decide (k<k+1)=true by simp,Bool.true_and] using hb

theorem enc_digit (B : ℕ) (hB : 0<B) (n x : ℕ) (hx : x<B^n) :
    enc B n (digit B x)=x := by
  induction n generalizing x with
  | zero => simp [enc] at *; omega
  | succ n ih =>
    have ht : x/B < B^n := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [pow_succ] using hx)
    have he : enc B n (fun i => digit B x (i+1)) = enc B n (digit B (x/B)) := by
      apply enc_congr
      intro i _
      simp [digit,pow_succ',Nat.div_div_eq_div_mul]
    rw [enc,he,ih _ ht]
    simp [digit,Nat.mod_add_div]

theorem guard_geom (B H n : ℕ) (hb : 1<B) :
    enc B n (fun _ => H) = (B^n-1)/(B-1)*H := by
  have hsum := geom_sum_mul_of_one_le (Nat.le_of_lt hb) n
  have he := Nat.div_eq_of_eq_mul_left (by omega : 0<B-1) hsum.symm
  rw [he,enc_sum,←Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

/-- A guard-bit comparison proves every represented inequality simultaneously.
The numerical verifier supplies bounds on its two unsigned slot operands. -/
theorem guard_sound (k n : ℕ) (f h : ℕ → ℕ)
    (hf : ∀ i<n, f i<2^k) (hh : ∀ i<n,h i<2^k)
    (hc : let B:=2^(k+1)
          let guard:=enc B n (fun _ => 2^k)
          (guard+enc B n f-enc B n h) &&& guard=guard) :
    ∀ i<n,h i≤f i := by
  let H := 2^k
  let B := 2^(k+1)
  let C := fun i => H+f i-h i
  have hH : 0<H := pow_pos (by decide) _
  have hB : B=H*2 := by simp [B,H,pow_succ]
  have hC : ∀ i<n,C i<B := by
    intro i hi
    have hfi := hf i hi
    change f i<H at hfi
    dsimp only [C]
    omega
  have he : enc B n C+enc B n h = enc B n (fun _ => H)+enc B n f := by
    rw [←enc_add,←enc_add]
    apply enc_congr
    intro i hi
    have hhi := hh i hi
    change h i<H at hhi
    dsimp [C]
    omega
  have he' : enc B n (fun _ => H)+enc B n f-enc B n h=enc B n C := by omega
  change (enc B n (fun _ => H)+enc B n f-enc B n h) &&& enc B n (fun _ => H)=
      enc B n (fun _ => H) at hc
  rw [he'] at hc
  intro i hi
  have hbit := congrArg (fun x : ℕ => x.testBit (k+(k+1)*i)) hc
  have hG := guard_bit k n i hi (fun _ => H) (fun j _ => by change H<B; omega)
  have hs := guard_bit k n i hi C hC
  dsimp only [B] at hbit
  simp only [Nat.testBit_and,hG,hs] at hbit
  have ht : H.testBit k=true := by simp [H]
  rw [ht,Bool.and_true] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hm := of_decide_eq_true hbit
  by_contra hnot
  have hlt : C i<2^k := by dsimp [C,H]; omega
  rw [Nat.div_eq_of_lt hlt] at hm
  omega

end MO121687.Radix
