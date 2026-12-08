import Mathlib

namespace A154258.PointwisePresieve

private def step (K : ℕ) : Equiv.Perm (ZMod K × ZMod K) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.2 - x.1, x.1)
  left_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> abel
  right_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> abel

private def pair (K i : ℕ) : ZMod K × ZMod K :=
  ((Nat.fib i : ZMod K), (Nat.fib (i+1) : ZMod K))

private theorem iterate_pair (K i t : ℕ) : (step K ^ t) (pair K i) = pair K (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change ((Nat.fib (i+t+1) : ZMod K), (Nat.fib (i+t) : ZMod K) + (Nat.fib (i+t+1) : ZMod K)) =
      ((Nat.fib (i+t+1) : ZMod K), (Nat.fib (i+t+2) : ZMod K))
    rw [Nat.fib_add_two (n := i+t), Nat.cast_add]

/-- A single positive period works for every Fibonacci index modulo K. -/
theorem common_period (K : ℕ) (hK : 0 < K) :
    ∃ T : ℕ, 0 < T ∧ ∀ i : ℕ, Nat.ModEq K (Nat.fib (i+T)) (Nat.fib i) := by
  classical
  letI : NeZero K := ⟨by omega⟩
  refine ⟨orderOf (step K), (isOfFinOrder_of_finite (step K)).orderOf_pos, ?_⟩
  intro i
  have h := iterate_pair K i (orderOf (step K))
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst h.symm)

theorem multiples {K T : ℕ} (period : ∀ i : ℕ, Nat.ModEq K (Nat.fib (i+T)) (Nat.fib i))
    (i k : ℕ) : Nat.ModEq K (Nat.fib (i+T*k)) (Nat.fib i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (period _).trans ih

private theorem growth_step {i : ℕ} (hi : 1 ≤ i) : Nat.fib (i+1) ≤ 2 * Nat.fib i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have h := Nat.fib_le_fib_succ (n := j)
  change Nat.fib (j+2) ≤ 2 * Nat.fib (j+1)
  rw [Nat.fib_add_two]
  omega

theorem growth {i : ℕ} (hi : 1 ≤ i) (k : ℕ) : Nat.fib (i+k) ≤ 2^k * Nat.fib i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      Nat.fib (i+k+1) ≤ 2 * Nat.fib (i+k) := growth_step (by omega)
      _ ≤ 2 * (2^k * Nat.fib i) := Nat.mul_le_mul_left 2 ih
      _ = 2^(k+1) * Nat.fib i := by ring

/-- Increase the ordinary index by a chosen period. Every divisor up to B is excluded;
the upper size bound on the starting offset is derived from the original open shell. -/
theorem competitor {B K h n m i j : ℕ} (hpos : 0 < h)
    (covers : ∀ d : ℕ, 1 < d → d ≤ B → d ∣ K) (evenK : 2 ∣ K)
    (period : Nat.ModEq K (Nat.fib (i+h)) (Nat.fib i))
    (large : B + 2 * 2^h + 5 ≤ m) (prime : m.Prime) (cap : n < (m+1)^2)
    (hi : 1<i) (hj : 1<j) (parity : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (equation : m^2 + Nat.fib i + Nat.fib j^2 = n) :
    ∃ r : ℕ, r < m^2 ∧ 3 ≤ r ∧ Odd r ∧ 1 < i+h ∧ 1 < j ∧
      (Odd (Nat.fib (i+h)) ∨ Odd (Nat.fib j)) ∧ r + Nat.fib (i+h) + Nat.fib j^2 = n ∧
      ∀ d : ℕ, 1<d → d≤B → ¬d∣r := by
  have shell : (m+1)^2 = m^2 + 2*m + 1 := by ring
  have offset : Nat.fib i ≤ 2*m := by omega
  have upper : Nat.fib (i+h) ≤ 2^h * (2*m) :=
    (growth (by omega : 1≤i) h).trans (Nat.mul_le_mul_left _ offset)
  have hm : 2*2^h+3 ≤ m := by omega
  have hprod := Nat.mul_le_mul_right m hm
  have far : Nat.fib (i+h)+3 ≤ m^2 := by nlinarith
  have inc : Nat.fib i < Nat.fib (i+h) :=
    (Nat.fib_lt_fib_succ (by omega : 2≤i)).trans_le (Nat.fib_mono (by omega))
  let r := m^2 + Nat.fib i - Nat.fib (i+h)
  have eqr : r + Nat.fib (i+h) = m^2 + Nat.fib i := by dsimp [r]; omega
  have congr : Nat.ModEq K r (m^2) :=
    period.add_right_cancel (show Nat.ModEq K (r+Nat.fib (i+h)) (m^2+Nat.fib i) from by simpa only [eqr] using (Nat.ModEq.rfl : Nat.ModEq K (m^2+Nat.fib i) (m^2+Nat.fib i)))
  have odd_square : Odd (m^2) := (prime.eq_two_or_odd'.resolve_left (by omega)).pow
  have r2 : r % 2 = m^2 % 2 := congr.of_dvd evenK
  have i2 : Nat.fib (i+h) % 2 = Nat.fib i % 2 := period.of_dvd evenK
  have rodd : Odd r := by
    obtain ⟨v,hv⟩ := odd_square
    exact ⟨r/2, by omega⟩
  have rowodd : Odd (Nat.fib (i+h)) ∨ Odd (Nat.fib j) := by
    rcases parity with ⟨v,hv⟩ | right
    · exact Or.inl ⟨Nat.fib (i+h)/2, by omega⟩
    · exact Or.inr right
  refine ⟨r,by omega,by omega,rodd,by omega,hj,rowodd,by omega,?_⟩
  intro d hd hdB divides
  have sq := (congr.dvd_iff (covers d hd hdB)).mp divides
  have qp := Nat.minFac_prime (show d≠1 by omega)
  have qdvd := qp.dvd_of_dvd_pow ((Nat.minFac_dvd d).trans sq)
  have eq := (Nat.prime_dvd_prime_iff_eq qp prime).mp qdvd
  have bound := Nat.minFac_le (by omega : 0<d)
  omega

/-- For every fixed sieve depth and every positive requested number of alternatives,
one progression of larger ordinary indices yields that many original-shell witnesses.
The residuals strictly decrease as the progression index increases. -/
theorem arbitrarily_many (B L : ℕ) :
    ∃ T M : ℕ, 0<T ∧ ∀ n m i j : ℕ, M≤m → m.Prime → n<(m+1)^2 → 1<i → 1<j →
      (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) → m^2+Nat.fib i+Nat.fib j^2=n →
      ∀ k : ℕ, 0<k → k≤L → ∃ r : ℕ, r<m^2 ∧ 3≤r ∧ Odd r ∧ 1<i+T*k ∧ 1<j ∧
        (Odd (Nat.fib (i+T*k)) ∨ Odd (Nat.fib j)) ∧ r+Nat.fib (i+T*k)+Nat.fib j^2=n ∧
        ∀ d : ℕ, 1<d → d≤B → ¬d∣r := by
  let K := Nat.factorial (B+2)
  have hK : 0<K := Nat.factorial_pos _
  obtain ⟨T,hT,period⟩ := common_period K hK
  refine ⟨T,B+2*2^(T*L)+5,hT,?_⟩
  intro n m i j hm prime cap hi hj par eq k hk hkL
  have leExp := Nat.mul_le_mul_left T hkL
  have lePow : (2:ℕ)^(T*k) ≤ 2^(T*L) := Nat.pow_le_pow_right (by decide) leExp
  apply competitor (B:=B) (K:=K) (h:=T*k) (i:=i) (j:=j) (n:=n) (m:=m) (Nat.mul_pos hT hk)
  · intro d hd hdB
    exact Nat.dvd_factorial (by omega) (by omega : d ≤ B+2)
  · exact Nat.dvd_factorial (by decide) (by omega : 2 ≤ B+2)
  · exact multiples period i k
  · omega
  · exact prime
  · exact cap
  · exact hi
  · exact hj
  · exact par
  · exact eq

theorem strictly_decreasing {T i j k l r v n : ℕ} (hT : 0<T) (hi : 1<i) (hkl : k<l)
    (hr : r+Nat.fib (i+T*k)+Nat.fib j^2=n)
    (hv : v+Nat.fib (i+T*l)+Nat.fib j^2=n) : v<r := by
  have hmul := Nat.mul_lt_mul_of_pos_left hkl hT
  have small : 2 ≤ i+T*k := by omega
  have next : i+T*k+1 ≤ i+T*l := by omega
  have inc := (Nat.fib_lt_fib_succ small).trans_le (Nat.fib_mono next)
  omega

end A154258.PointwisePresieve
