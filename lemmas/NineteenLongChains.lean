import PrimeHalfNineteen

/-! Surviving seed residues, path disjointness, and the residue counts modulo 19 for
three cyclotomic indices differing by powers of three. -/

namespace NineteenLongChains

open ModThreeElementary (IsPrime)
open Level24PrimeHalves (halfIter)

theorem surviving_seed {n p : Nat} (start : p ∣ n) (prime : IsPrime p)
    (gt : 5 < p) (ordinary : p ≠ 53) (active : p % 19 ≠ 1) (absent : ¬19 ∣ n)
    (close : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n)
    (long : ∀ j : Nat, j ≤ 15 → IsPrime (halfIter j p)) : p % 19 = 10 := by
  obtain ⟨i, _, upper, _, _, _, comp⟩ :=
    PrimeHalfNineteen.first_composite start prime gt ordinary active absent close
  have big : 15 < i := Nat.lt_of_not_ge (fun h => comp (long i h))
  have tab : ∀ r : Fin 19, 15 < PrimeHalfNineteen.bound r.val → r.val = 10 := by decide
  exact tab ⟨p%19,Nat.mod_lt _ (by decide)⟩ (Nat.lt_of_lt_of_le big upper)

/-- Position of each class on the orbit starting at 10 under x ↦ (x+1)/2. -/
private def position (r : Nat) : Nat :=
  [10,15,8,14,17,9,5,3,2,11,6,13,7,4,12,16,18,0].idxOf r

private theorem position_table :
    ∀ i : Fin 18, ∀ z : Fin 19,
    (2^i.val * z.val + 1) % 19 = (10 + 2^i.val) % 19 → position z.val = i.val := by
  decide

private theorem read_position {p i z : Nat} (hi : i < 18) (hp : p%19 = 10)
    (affine : 2^i*z + 1 = p + 2^i) : position (z%19) = i := by
  apply position_table ⟨i,hi⟩ ⟨z%19,Nat.mod_lt _ (by decide)⟩
  change (2^i*(z%19)+1)%19 = (10+2^i)%19
  calc
    _ = (2^i*z+1)%19 := by
      rw [Nat.add_mod (2^i*(z%19)) 1 19, Nat.add_mod (2^i*z) 1 19,
        Nat.mul_mod (2^i) (z%19) 19, Nat.mul_mod (2^i) z 19, Nat.mod_mod]
    _ = (p+2^i)%19 := congrArg (fun a : Nat => a%19) affine
    _ = _ := by rw [← Nat.mod_add_mod p 19 (2^i), hp]

/-- A common vertex of two paths with the stated exact halving identities
recovers both its depth and its seed. This holds for eighteen distinct depths. -/
theorem common_vertex {p q z i j : Nat} (hi : i < 18) (hj : j < 18)
    (hp : p%19 = 10) (hq : q%19 = 10)
    (ha : 2^i*z+1=p+2^i) (hb : 2^j*z+1=q+2^j) : i=j ∧ p=q := by
  have ei := read_position hi hp ha
  have ej := read_position hj hq hb
  have eqn : i=j := ei.symm.trans ej
  rw [← eqn] at hb
  exact ⟨eqn, Nat.add_right_cancel (ha.symm.trans hb)⟩

/-- Discrete logarithm to base 10 for units modulo 19. Zero has sentinel 18. -/
def logTen (r : Nat) : Nat :=
  [1,10,5,12,6,3,11,15,17,18,9,14,7,13,16,8,4,2].idxOf r

private theorem power_period (m : Nat) : 10^m%19 = 10^(m%18)%19 := by
  have e : m = 18*(m/18)+m%18 := by omega
  calc
    _ = 10^(18*(m/18)+m%18)%19 := congrArg (fun j : Nat => 10^j%19) e
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (10^18) (m/18) 19,
        show (10:Nat)^18%19=1 by decide]
      simp

theorem log_exponent (t : Nat) : logTen (10^t%19) = t%18 := by
  rw [power_period]
  have table : ∀ j : Fin 18, logTen (10^j.val%19) = j.val := by decide
  exact table ⟨_,Nat.mod_lt _ (by decide)⟩

/-- Count the prime factors whose residue is ten. The arithmetic statement
allows repetition; squarefreeness is needed when turning the count into distinct primes. -/
def countTen : List Nat → Nat
  | [] => 0
  | x::xs => if x%19=10 then countTen xs + 1 else countTen xs

theorem product_residue (xs : List Nat) (allowed : ∀ x ∈ xs, x%19=1 ∨ x%19=10) :
    xs.prod%19 = 10^(countTen xs)%19 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have tail := ih (fun t ht => allowed t (List.mem_cons_of_mem _ ht))
    have head := allowed x (by simp)
    rw [List.prod_cons, Nat.mul_mod x xs.prod 19, tail]
    rcases head with h | h
    · simp [countTen,h]
    · simp only [countTen,h,if_pos, Nat.pow_succ]
      rw [Nat.mul_mod (10 ^ countTen xs) 10 19, Nat.mul_comm]

theorem minimum_count (xs : List Nat) (allowed : ∀ x ∈ xs, x%19=1 ∨ x%19=10) :
    logTen (xs.prod%19) ≤ countTen xs := by
  rw [product_residue xs allowed, log_exponent]
  exact Nat.mod_le _ _

theorem eighteen_factors (xs : List Nat) (allowed : ∀ x ∈ xs, x%19=1 ∨ x%19=10)
    (identity : xs.prod%19=1) (positive : 0 < countTen xs) :
    18 ∣ countTen xs ∧ 18 ≤ countTen xs := by
  have t := log_exponent (countTen xs)
  rw [← product_residue xs allowed,identity] at t
  change 0 = countTen xs % 18 at t
  exact ⟨Nat.dvd_of_mod_eq_zero t.symm, by omega⟩

/-- G(y)=(1+y^r)/(1+y) in the finite field at a unit denominator. -/
private def ratio (y r : Nat) : Nat :=
  ((1 + y^r % 19) * ((1+y)^17 % 19)) % 19

/-- Logarithms of G(y), G(y^3)/G(y), and 1/G(y^3), in index order. -/
def logs (y r : Nat) : Nat × Nat × Nat :=
  let a := ratio y r
  let b := ratio (y^3%19) r
  (logTen a, logTen ((b * (a^17%19))%19), logTen (b^17%19))

theorem triple_cost : ∀ y : Fin 19, ∀ r : Fin 9,
    y.val^9%19=1 → y.val^3%19≠1 → r.val%3≠0 → r.val≠1 →
    let l := logs y.val r.val
    l.1 + l.2.1 + l.2.2 = 18 ∨ l.1 + l.2.1 + l.2.2 = 36 := by decide

theorem level24_five : logs (53^(2^24)%19) 5 = (7,17,12) := by
  rw [← Level24SeedArithmetic.squareResidue_eq 53 19 24] <;> decide

/-- Discrete logarithms for the normalized triple at indices 1, 3 and 9. -/
def normalizedLogs (x : Nat) : Nat × Nat × Nat :=
  let a := ((x+1)*10)%19
  let b := ((x^3%19+1)*10)%19
  (logTen a, logTen ((b*(a^17%19))%19), logTen (b^17%19))

theorem normalized_cost : ∀ y : Fin 19, y.val^9%19=1 → y.val^3%19≠1 →
    let l := normalizedLogs y.val
    l.1 + l.2.1 + l.2.2 = 18 ∨ l.1 + l.2.1 + l.2.2 = 36 := by decide

theorem level24_normalized : normalizedLogs 4 = (3,13,2) := by decide

end NineteenLongChains
