import Base17Fermat

namespace Base17ProperDivisor

private def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prod f k * f k

private theorem prod_add (f : Nat → Nat) (a b : Nat) :
    prod f (a+b) = prod f a * prod (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [prod]
  | succ b ih =>
    change prod f (a+b) * f (a+b) = prod f a * (prod (fun i => f (a+i)) b * f (a+b))
    rw [ih, Nat.mul_assoc]

private theorem prod_scale (f : Nat → Nat) (a k : Nat) :
    prod (fun j => a*f j) k = a^k * prod f k := by
  induction k with
  | zero => simp [prod]
  | succ k ih => simp only [prod, ih, Nat.pow_succ]; ac_rfl

private theorem prod_congr_mod {f g : Nat → Nat} (k m : Nat) (h : ∀ i, f i % m = g i % m) :
    prod f k % m = prod g k % m := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prod, Nat.mul_mod _ (f k), Nat.mul_mod _ (g k), ih, h]

private theorem split_even_odd (k : Nat) :
    prod (fun i => i+1) (2*k) = prod (fun i => 2*(i+1)) k * prod (fun i => 2*i+1) k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega]
    simp only [prod, ih, show 2*(k+1) = 2*k+1+1 by omega]
    ac_rfl

private theorem double_product (k : Nat) :
    2^(2*k) * prod (fun i => i+1) (2*k) % (2*k+1) =
      prod (fun i => i+1) (2*k) % (2*k+1) := by
  let n := 2*k+1
  have shift : prod (fun i => 2*(k+i+1)) k % n = prod (fun i => 2*i+1) k % n := by
    apply prod_congr_mod
    intro i
    rw [show 2*(k+i+1) = n+(2*i+1) by dsimp [n]; omega, Nat.add_mod_left]
  rw [← prod_scale, split_even_odd]
  conv => lhs; arg 1; arg 2; rw [show 2*k = k+k by omega]
  rw [prod_add, Nat.mul_mod, Nat.mul_mod (prod (fun i => 2*(i+1)) k) (prod (fun i => 2*i+1) k)]
  exact congrArg (fun t => ((prod (fun i => 2*(i+1)) k % n)*t) % n) shift

private theorem dvd_diff {a b n : Nat} (h : b ≤ a) (eqn : a%n=b%n) : n ∣ a-b := by
  refine ⟨a/n-b/n, ?_⟩
  rw [Nat.mul_sub]
  have ha := Nat.mod_add_div a n
  have hb := Nat.mod_add_div b n
  omega

private theorem factorial_coprime {n k : Nat} (lt : k < n)
    (noFactor : ∀ d, d ∣ n → d < n → 1 < d → False) :
    n.gcd (prod (fun i => i+1) k) = 1 := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    have last : n.gcd (k+1) = 1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro c dn dk
      have pos := Nat.pos_of_dvd_of_pos dk (Nat.succ_pos k)
      have small := Nat.le_of_dvd (Nat.succ_pos k) dk
      by_cases one : c=1
      · exact one
      · exact False.elim (noFactor c dn (by omega) (by omega))
    rw [prod, Nat.gcd_mul_right_right_of_gcd_eq_one (ih (by omega)), last]

/-- The base-two Fermat test for odd natural numbers, in proper-divisor form. -/
theorem exists_proper_divisor {n : Nat} (large : 1 < n) (odd : n%2=1)
    (failure : 2^(n-1)%n ≠ 1) : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
  apply Classical.byContradiction
  intro no
  let k := n/2
  have repr : n = 2*k+1 := by dsimp [k]; omega
  let fact := prod (fun i => i+1) (2*k)
  have pos : 1 ≤ 2^(2*k) := Nat.two_pow_pos _
  have perm : 2^(2*k)*fact%n=fact%n := by
    change 2^(2*k)*prod (fun i => i+1) (2*k)%n=prod (fun i => i+1) (2*k)%n
    conv => lhs; arg 2; rw [repr]
    conv => rhs; arg 2; rw [repr]
    exact double_product k
  have divisible : n ∣ (2^(2*k)-1)*fact := by
    have h := dvd_diff (Nat.le_mul_of_pos_left fact pos) perm
    rwa [Nat.sub_mul, Nat.one_mul]
  have cop : n.gcd fact = 1 := factorial_coprime (by omega)
    (fun d dn lt lower => no ⟨d,lower,lt,dn⟩)
  have reduced := (Nat.dvd_mul_gcd_iff_dvd_mul (k := n) (n := 2^(2*k)-1) (m := fact)).mpr divisible
  rw [cop, Nat.mul_one] at reduced
  obtain ⟨q, hq⟩ := reduced
  have power : 2^(2*k) = 1+n*q := by omega
  apply failure
  rw [show n-1 = 2*k by omega, power, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt large]

set_option exponentiation.threshold 1024

theorem proper512 : ∃ d, 1 < d ∧ d < Base17Fermat.cofactor 512 ∧ d ∣ Base17Fermat.cofactor 512 :=
  exists_proper_divisor (by decide +kernel) (by decide +kernel) Base17Fermat.fails512

theorem proper1024 : ∃ d, 1 < d ∧ d < Base17Fermat.cofactor 1024 ∧ d ∣ Base17Fermat.cofactor 1024 :=
  exists_proper_divisor (by decide +kernel) (by decide +kernel) Base17Fermat.fails1024

end Base17ProperDivisor
