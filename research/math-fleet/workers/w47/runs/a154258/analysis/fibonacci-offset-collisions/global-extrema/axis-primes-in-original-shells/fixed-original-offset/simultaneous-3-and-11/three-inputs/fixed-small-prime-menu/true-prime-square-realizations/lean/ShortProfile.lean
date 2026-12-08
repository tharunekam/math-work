import KnownOrder

namespace A154258.ShortProfile
open KernelPratt Pocklington

structure Profile where
  root : ℕ
  labels : List (ℕ × ℕ × ℕ × ℕ)
  hint : ℕ → ℕ

def Factual (r : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  Odd q.1 ∧ 1 < q.2.2.1 ∧ 1 < q.2.2.2 ∧
    (Odd (Nat.fib q.2.2.1) ∨ Odd (Nat.fib q.2.2.2)) ∧
    q.1+Nat.fib q.2.2.1+(Nat.fib q.2.2.2)^2=r^2+q.2.1

instance (r : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Decidable (Factual r q) := by
  unfold Factual
  infer_instance

/-- A listed positive falls in the three registered offsets and has
genuine original Fibonacci shift below the exact finite cutoff. -/
def InOriginalShortRange (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (q.2.1=3 ∨ q.2.1=11 ∨ q.2.1=27) ∧ Nat.fib q.2.2.1+(Nat.fib q.2.2.2)^2 < 9000

instance (q : ℕ × ℕ × ℕ × ℕ) : Decidable (InOriginalShortRange q) := by
  unfold InOriginalShortRange
  infer_instance

def Negative (n w : ℕ) : Prop :=
  (1 < w ∧ w < n ∧ n % w = 0) ∨
    (value (lowBits 512 (n-1)) = n-1 ∧
      (w : ZMod n) ≠ 0 ∧
      (modPow n w (lowBits 512 (n-1)) : ZMod n) ≠ 1)

instance (n w : ℕ) : Decidable (Negative n w) := by unfold Negative; infer_instance

theorem negative_composite {n w : ℕ} (h : Negative n w) : ¬ n.Prime := by
  intro prime
  rcases h with ⟨lo,hi,zero⟩|⟨bits,unit,failed⟩
  · rcases prime.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero zero) with one|self <;> omega
  · let : Fact n.Prime := ⟨prime⟩
    exact (power_ne_one (lowBits 512 (n-1)) bits failed) (ZMod.pow_card_sub_one_eq_one unit)

def Row (a : Profile) (h i j : ℕ) : Prop :=
  let u := Nat.fib i + (Nat.fib j)^2
  let n := a.root^2+h-u
  n=a.root^2 ∨ (n,h,i,j) ∈ a.labels ∨ Negative n (a.hint (9000+h-u))

instance (a : Profile) (h i j : ℕ) : Decidable (Row a h i j) := by unfold Row; infer_instance

def Checked (a : Profile) : Prop :=
  ∀ h : Fin 28, (h.val = 3 ∨ h.val = 11 ∨ h.val = 27) →
  ∀ i : Fin 21, ∀ j : Fin 12, 1 < i.val → 1 < j.val →
  (Nat.fib i.val+(Nat.fib j.val)^2)%2=1 →
  Nat.fib i.val+(Nat.fib j.val)^2 < 9000 → Row a h.val i.val j.val

instance (a : Profile) : Decidable (Checked a) := by unfold Checked; infer_instance

theorem square_composite {r : ℕ} (big : 1 < r) : ¬ (r^2).Prime := by
  have divides : r ∣ r^2 := ⟨r,by ring⟩
  have small : r < r^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_lt_mul_of_pos_left big (show 0 < r by omega)
  intro prime
  rcases prime.eq_one_or_self_of_dvd r divides with one|self <;> omega

/-- A certificate covers unbounded indices in the three short-shift fibers. -/
theorem exact_short_fiber (a : Profile) (verified : Checked a)
    (rootBig : 1 < a.root) (parity : a.root^2%2=1)
    {h i j n : ℕ} (hh : h=3 ∨ h=11 ∨ h=27) (hi : 1 < i) (hj : 1 < j)
    (prime : n.Prime) (odd : Odd n) (represented : n+Nat.fib i+(Nat.fib j)^2=a.root^2+h)
    (short : Nat.fib i+(Nat.fib j)^2 < 9000) : (n,h,i,j) ∈ a.labels := by
  let u := Nat.fib i+(Nat.fib j)^2
  have eq : n+u=a.root^2+h := by dsimp [u]; omega
  have ib : i < 21 := by
    by_contra! bad
    have up : 10946≤Nat.fib i := Nat.fib_mono bad
    omega
  have jb : j < 12 := by
    by_contra! bad
    have up : 144≤Nat.fib j := Nat.fib_mono bad
    have sq := Nat.pow_le_pow_left up 2
    omega
  have no : n%2=1 := Nat.odd_iff.mp odd
  have uo : u%2=1 := by rcases hh with e|e|e <;> omega
  have v := verified ⟨h,by omega⟩ hh ⟨i,ib⟩ ⟨j,jb⟩ hi hj uo short
  change a.root^2+h-u = a.root^2 ∨ (a.root^2+h-u,h,i,j) ∈ a.labels ∨
    Negative (a.root^2+h-u) (a.hint (9000+h-u)) at v
  have k : a.root^2+h-u=n := by omega
  rw [k] at v
  rcases v with same|mem|neg
  · exact False.elim (square_composite rootBig (same ▸ prime))
  · exact mem
  · exact False.elim (negative_composite neg prime)

#print axioms exact_short_fiber
end A154258.ShortProfile
