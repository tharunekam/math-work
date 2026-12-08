import PrimeParabola
import SparseSidonCriterion
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
Bertrand's postulate controls the gaps between successive Erdős–Turán blocks.
The constants in both endpoint and intervening-cutoff bounds are independent of
the prescribed finite initial Sidon set.
-/

namespace DenseSidon.BertrandChain
open DenseSidon.Greedy DenseSidon.Blocks DenseSidon.Sparse

private structure Stage where
  mem : ℕ → Prop
  cap : ℕ
  two : 2 ≤ cap
  bounded : ∀ x, mem x → 0 < x ∧ x ≤ cap
  sidon : Sidon mem

private noncomputable def nextPrime (s : Stage) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul s.cap (by have := s.two; omega)).choose

private theorem next_spec (s : Stage) :
    (nextPrime s).Prime ∧ s.cap < nextPrime s ∧ nextPrime s ≤ 2*s.cap :=
  (Nat.exists_prime_lt_and_le_two_mul s.cap (by have := s.two; omega)).choose_spec

private noncomputable def extend (s : Stage) : Stage := by
  let p := nextPrime s
  let L := 2*p*p
  obtain ⟨hp,above,_⟩ := next_spec s
  have two : 2 < p := lt_of_le_of_lt s.two above
  have pl : 2*p ≤ L := by
    have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
    simpa only [Nat.mul_one] using h
  have bound (x : ℕ) (hx : primeBlock p x) : x+p < L := by
    obtain ⟨i,hi,rfl⟩ := hx
    exact parabola_bound hi
  have spacing (x y : ℕ) (hx : primeBlock p x) (hy : primeBlock p y) (lt : x<y) :
      x+s.cap < y := by
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    rcases lt_trichotomy i j with less | eq | more
    · have := parabola_spacing (p:=p) (by omega) less; omega
    · subst j; omega
    · have := parabola_spacing (p:=p) (by omega) more; omega
  refine ⟨appendAt s.mem (primeBlock p) L, L+L, by omega, ?_, ?_⟩
  · intro x hx
    rcases hx with old | ⟨b,hb,rfl⟩
    · have h := s.bounded x old; omega
    · have h := bound b hb; omega
  · exact sidon_appendAt (U:=L-p-1) s.sidon
      (primeBlock_sidon two (fun _ _ => hp.dvd_mul.mp))
      (fun x hx => (s.bounded x hx).2)
      (fun x hx => by have := bound x hx; omega) (by omega) (by omega) spacing

private noncomputable def stages (seed : Stage) : ℕ → Stage
  | 0 => seed
  | n+1 => extend (stages seed n)

private def members (s : Stage) (x : ℕ) : Prop := ∃ n, (stages s n).mem x

private theorem cap_step (s : Stage) (n : ℕ) :
    (stages s (n+1)).cap = 4*(nextPrime (stages s n))^2 := by
  change 2*_ * _ + 2*_ * _ = 4*_ ^2
  ring

private theorem cap_increases (s : Stage) (n : ℕ) :
    (stages s n).cap < (stages s (n+1)).cap := by
  rw [cap_step]
  have h := (next_spec (stages s n)).2.1
  have hp := (stages s n).two
  nlinarith [Nat.le_mul_self (nextPrime (stages s n))]

private theorem cap_ge_index (s : Stage) (n : ℕ) : n ≤ (stages s n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := cap_increases s n; omega

private theorem persists (s : Stage) {n m x : ℕ}
    (le : n≤m) (hx : (stages s n).mem x) : (stages s m).mem x := by
  induction le with
  | refl => exact hx
  | step i ih => exact Or.inl ih

private theorem union_sidon (s : Stage) : Sidon (members s) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let n := i+j+k+l
  exact (stages s n).sidon a b c d
    (persists s (by dsimp [n]; omega) hi) (persists s (by dsimp [n]; omega) hj)
    (persists s (by dsimp [n]; omega) hk) (persists s (by dsimp [n]; omega) hl) eq

end DenseSidon.BertrandChain
