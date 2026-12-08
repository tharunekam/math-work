import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

namespace A154258.SharpPrimeBudgets

def fibPair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 => let z := fibPair k; (z.2,z.1+z.2)

theorem fibPair_eq (i : ℕ) : fibPair i = (Nat.fib i,Nat.fib (i+1)) := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [fibPair,h]
    change (Nat.fib (i+1), Nat.fib i+Nat.fib (i+1)) = (Nat.fib (i+1),Nat.fib (i+2))
    rw [Nat.fib_add_two]

def RepresentsWith (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧
    p+Nat.fib i+(Nat.fib j)^2=n

structure Case where
  input : ℕ
  cap : ℕ
  primes : List ℕ
  divisor : ℕ → ℕ

def Row (c : Case) (i j : ℕ) : Prop :=
  let a := (fibPair i).1
  let b := (fibPair j).1
  let u := a+b^2
  let p := c.input-u
  let q := c.divisor (21*i+j)
  1 < i → 1 < j → (a%2=1 ∨ b%2=1) → u≤c.input → 2≤p → p%2=1 → p≤c.cap →
    p∈c.primes ∨ (1 < q ∧ q < p ∧ p%q=0)

instance (c : Case) (i j : ℕ) : Decidable (Row c i j) := by unfold Row; infer_instance

def Checked (c : Case) : Prop := ∀ i : Fin 40, ∀ j : Fin 21, Row c i.val j.val
instance (c : Case) : Decidable (Checked c) := by unfold Checked; infer_instance

theorem complete {c : Case} (ok : Checked c) (range : c.input≤64000000)
    {p : ℕ} (repr : RepresentsWith c.input p) (bound : p≤c.cap) : p∈c.primes := by
  obtain ⟨hp,odd,i,j,hi,hj,par,eq⟩ := repr
  have ib : i < 40 := by
    by_contra! bad
    have up : 102334155≤Nat.fib i := Nat.fib_mono bad
    omega
  have jb : j < 21 := by
    by_contra! bad
    have up : 10946≤Nat.fib j := Nat.fib_mono bad
    have sq := Nat.pow_le_pow_left up 2
    omega
  have v := ok ⟨i,ib⟩ ⟨j,jb⟩
  dsimp only [Row] at v
  simp only [fibPair_eq] at v
  have sub : c.input-(Nat.fib i+(Nat.fib j)^2)=p := by omega
  rw [sub] at v
  have par' : Nat.fib i%2=1 ∨ Nat.fib j%2=1 := par.imp Nat.odd_iff.mp Nat.odd_iff.mp
  rcases v hi hj par' (by omega) hp.two_le (Nat.odd_iff.mp odd) bound with yes|⟨lo,lt,dv⟩
  · exact yes
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero dv) with one|same <;> omega

#print axioms complete
end A154258.SharpPrimeBudgets
