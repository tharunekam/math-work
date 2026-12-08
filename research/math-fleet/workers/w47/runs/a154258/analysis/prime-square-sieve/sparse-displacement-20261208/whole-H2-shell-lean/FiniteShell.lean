import Mathlib

namespace A154258.FiniteShell

structure Witness where
  slot : ℕ
  s : ℕ
  t : ℕ
  deriving Inhabited, DecidableEq

abbrev Good (m n U : ℕ) (f p : ℕ → ℕ) (w : Witness) : Prop :=
  p w.slot ≠ m^2 ∧ 3 ≤ p w.slot ∧ p w.slot % 2 = 1 ∧
  1 < w.s ∧ w.s < U ∧ 1 < w.t ∧ w.t < U ∧
  (f w.s % 2 = 1 ∨ f w.t % 2 = 1) ∧ p w.slot + f w.s + (f w.t)^2 = n

abbrev RowCheck (m U : ℕ) (f p : ℕ → ℕ) (i j : ℕ) (w : Witness) : Prop :=
  1 < i → 1 < j → (f i%2=1 ∨ f j%2=1) → f i+(f j)^2≤2*m →
  Good m (m^2+f i+(f j)^2) U f p w

def Survives (m n : ℕ) : Prop :=
  ∃ r s t : ℕ, r ≠ m^2 ∧ 3 ≤ r ∧ Odd r ∧ 1<s ∧ 1<t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r+Nat.fib s+(Nat.fib t)^2=n ∧
    ∀ d : ℕ, 1<d → d<r → d∣r → m≤d

theorem recover_fib_table (U : ℕ) (f : ℕ → ℕ) (zero : f 0=0) (one : f 1=1)
    (step : ∀ k : ℕ, k+2<U → f (k+2)=f k + f (k+1)) :
    ∀ k : ℕ, k<U → f k=Nat.fib k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases k with _|k
    · simpa only [Nat.fib_zero] using zero
    rcases k with _|k
    · change f 1 = Nat.fib 1
      simpa only [Nat.fib_one] using one
    change f (k+2) = Nat.fib (k+2)
    calc
      f (k+2) = f k + f (k+1) := step _ hk
      _ = Nat.fib k + Nat.fib (k+1) := congrArg₂ (·+·) (ih k (by omega) (by omega)) (ih (k+1) (by omega) (by omega))
      _ = Nat.fib (k+2) := Nat.fib_add_two.symm

private theorem odd_of_rem {n : ℕ} (h : n%2=1) : Odd n := ⟨n/2,by omega⟩

theorem witness_sound {m n U : ℕ} {f p : ℕ → ℕ} {w : Witness}
    (fib : ∀ k : ℕ, k<U → f k=Nat.fib k) (primes : ∀ k, (p k).Prime)
    (good : Good m n U f p w) : Survives m n := by
  rcases good with ⟨ne,sz,odd,hs,hsU,ht,htU,par,eq⟩
  rw [fib _ hsU,fib _ htU] at par eq
  refine ⟨p w.slot,w.s,w.t,ne,sz,odd_of_rem odd,hs,ht,par.imp odd_of_rem odd_of_rem,eq,?_⟩
  intro d hd hlt dv
  rcases (primes w.slot).eq_one_or_self_of_dvd d dv with e|e <;> omega

/-- A finite index rectangle suffices for every eligible translate in a whole prime-square
shell. The hypotheses on its two open edges make the coverage independent of the given representation. -/
theorem complete_shell {m I J U : ℕ} {f p : ℕ → ℕ}
    (hI : I<U) (hJ : J<U) (edgeI : 2*m < f I) (edgeJ : 2*m < (f J)^2)
    (fib : ∀ k : ℕ, k<U → f k=Nat.fib k) (primes : ∀ k, (p k).Prime)
    (table : ∀ x : Fin I, ∀ y : Fin J, ∃ w : Witness, RowCheck m U f p x.val y.val w)
    (n i j : ℕ) (cap : n<(m+1)^2) (hi : 1 < i) (hj : 1 < j)
    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (sum : m^2+Nat.fib i+(Nat.fib j)^2=n) : Survives m n := by
  have cap_eq : (m+1)^2 = m^2+2*m+1 := by ring
  have bound : Nat.fib i+(Nat.fib j)^2≤2*m := by omega
  have iI : i<I := by
    by_contra bad
    have le := Nat.fib_mono (show I ≤ i by omega)
    rw [fib I hI] at edgeI
    omega
  have jJ : j<J := by
    by_contra bad
    have le := Nat.pow_le_pow_left (Nat.fib_mono (show J ≤ j by omega)) 2
    rw [fib J hJ] at edgeJ
    omega
  obtain ⟨w,hw⟩ := table ⟨i,iI⟩ ⟨j,jJ⟩
  have fi := fib i (by omega)
  have fj := fib j (by omega)
  have par : f i%2=1 ∨ f j%2=1 := by
    rw [fi,fj]
    rcases eligible with ⟨k,h⟩|⟨k,h⟩ <;> omega
  have g := hw hi hj par (by simpa only [fi,fj] using bound)
  have eq : m^2+f i+(f j)^2=n := by simpa only [fi,fj] using sum
  rw [eq] at g
  exact witness_sound fib primes g

end A154258.FiniteShell
