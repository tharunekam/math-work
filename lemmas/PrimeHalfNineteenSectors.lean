import Level24ActiveComponents

/-! Active prime-power components modulo 19 at every positive dyadic level. -/

namespace PrimeHalfNineteenSectors

private abbrev orbit (a : Nat) : Prop :=
  a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 9 ∨ a = 16 ∨ a = 17

private theorem table : ∀ a : Fin 19, orbit a.val →
    a.val^9 % 19 = 1 ∧
    (∀ b : Fin 9, b.val % 3 ≠ 0 → orbit (a.val ^ b.val % 19)) ∧
    (∀ b : Fin 9, b.val ≠ 1 → a.val ^ b.val % 19 ≠ a.val) := by decide

private theorem reduce_pow {a : Nat} (h : a ^ 9 % 19 = 1) (j : Nat) :
    a^j % 19 = a^(j % 9) % 19 := by
  have e : j = 9*(j/9) + j%9 := by omega
  calc
    _ = a^(9*(j/9) + j%9) % 19 := congrArg (fun z : Nat => a^z % 19) e
    _ = _ := by rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a^9) (j/9), h]; simp

private theorem pow_reduced {x : Nat} (h : orbit (x%19)) (j : Nat) :
    x^j % 19 = (x%19)^(j%9) % 19 := by
  rw [Nat.pow_mod x j 19]
  exact reduce_pow (table ⟨_, Nat.mod_lt _ (by decide)⟩ h).1 j

private theorem orbit_power {x : Nat} (h : orbit (x%19)) {j : Nat} (unit : j%3 ≠ 0) :
    orbit (x^j % 19) := by
  rw [pow_reduced h]
  apply (table ⟨_, Nat.mod_lt _ (by decide)⟩ h).2.1 ⟨j%9, Nat.mod_lt _ (by decide)⟩
  change j%9%3 ≠ 0
  rwa [Nat.mod_mod_of_dvd j (by decide : 3 ∣ 9)]

private theorem base_orbit (k : Nat) : orbit (53^(2^(k+1)) % 19) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ 2 (k+1), Nat.pow_mul]
    exact orbit_power ih (by decide : 2%3 ≠ 0)

private theorem mod_three_power {r : Nat} (h : r%3 ≠ 0) (e : Nat) : r^e%3 ≠ 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have a : r%3 = 1 ∨ r%3 = 2 := by omega
    have b : r^e%3 = 1 ∨ r^e%3 = 2 := by omega
    rcases a with a | a <;> rcases b with b | b <;> rw [a,b] <;> decide

/-- The quotient at index r^(e+1), with X fixed at the specified dyadic level. -/
def component (k r e : Nat) : Nat :=
  let y := (53^(2^k))^(r^e)
  (y^r+1)/(y+1)

private theorem above_one {C : Nat} (h0 : C ≠ 0) (h1 : C ≠ 1) : 1 < C := by omega

private theorem quotient_active {y r : Nat} (yOrbit : orbit (y%19))
    (rOdd : r%2 = 1) (rClass : r%9 ≠ 1) :
    1 < (y^r+1)/(y+1) ∧ ((y^r+1)/(y+1))%19 ≠ 1 := by
  let C := (y^r+1)/(y+1)
  have product : (y+1)*C = y^r+1 := Level24ActiveComponents.actual_quotient y r rOdd
  have mismatch : y^r%19 ≠ y%19 := by
    rw [pow_reduced yOrbit]
    exact (table ⟨_, Nat.mod_lt _ (by decide)⟩ yOrbit).2.2 ⟨_, Nat.mod_lt _ (by decide)⟩ rClass
  have nonone : C%19 ≠ 1 := by
    intro eq
    have res := congrArg (fun v : Nat => v%19) product
    change (y+1)*C % 19 = (y^r+1)%19 at res
    rw [Nat.mul_mod, eq, Nat.mul_one, Nat.mod_mod] at res
    rw [Nat.add_mod y 1 19, Nat.add_mod (y^r) 1 19] at res
    omega
  have pos : C ≠ 0 := by intro e; rw [e,Nat.mul_zero] at product; omega
  have ne1 : C ≠ 1 := by intro e; apply nonone; rw [e] <;> decide
  exact ⟨above_one pos ne1, nonone⟩

/-- Every allowable odd base r contributes an active component for every index r^(e+1).
The case of prime r identifies the usual cyclotomic factor. -/
theorem active {k r e t : Nat} (kpos : 0 < k) (rOdd : r%2 = 1) (rUnit : r%3 ≠ 0)
    (rClass : r%9 ≠ 1) (odd : t%2 = 1) (index_dvd : r^(e+1) ∣ t) :
    1 < component k r e ∧ component k r e % 19 ≠ 1 ∧
      component k r e ∣ ((53^(2^k))^t + 1)/2 := by
  let x := 53^(2^k)
  let y := x^(r^e)
  have ox : orbit (x%19) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact base_orbit j
  have oy : orbit (y%19) := orbit_power ox (mod_three_power rUnit e)
  obtain ⟨large, nonone⟩ := quotient_active oy rOdd rClass
  refine ⟨large, nonone, ?_⟩
  have oddY : y%2 = 1 := by
    change ((53^(2^k))^(r^e))%2 = 1
    rw [Nat.pow_mod _ (r^e) 2, Nat.pow_mod 53 (2^k) 2]
    simp
  have even : 2 ∣ y+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have seed := Level24ActiveComponents.quotient_seed even rOdd
  have convert : y^r = x^(r^(e+1)) := by rw [Nat.pow_succ r e, Nat.pow_mul]
  rw [convert] at seed
  apply Level24ActiveComponents.lift_to_half _ odd index_dvd
  change 2 * ((y^r+1)/(y+1)) ∣ x^(r^(e+1))+1
  rwa [convert]

private theorem multiple_five_power (a : Nat) : 53^(a*5) % 11 = 1 := by
  rw [Nat.mul_comm a 5, Nat.pow_mul, Nat.pow_mod (53^5) a 11,
    show (53:Nat)^5%11 = 1 by decide]
  simp

/-- The sectors at indices 25,125,... are invisible to the modulus-eleven
selection, at every dyadic level. -/
theorem five_invisible (k e : Nat) : component k 5 (e+1) % 11 = 1 := by
  let y := (53^(2^k))^(5^(e+1))
  let C := (y^5+1)/(y+1)
  have hy : y%11 = 1 := by
    change (53^(2^k))^(5^(e+1)) % 11 = 1
    rw [← Nat.pow_mul, Nat.pow_succ 5 e, ← Nat.mul_assoc]
    exact multiple_five_power _
  have hy5 : y^5%11 = 1 := by rw [Nat.pow_mod y 5 11, hy] <;> decide
  have hp := congrArg (fun v : Nat => v%11) (Level24ActiveComponents.actual_quotient y 5 (by decide))
  change (y+1)*C % 11 = (y^5+1)%11 at hp
  rw [Nat.mul_mod, Nat.add_mod y 1 11, hy, Nat.add_mod (y^5) 1 11, hy5] at hp
  change (2 * (C%11))%11 = 2 at hp
  change C%11 = 1
  omega

end PrimeHalfNineteenSectors
