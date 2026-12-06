import Lean

/-! Elementary arithmetic in the W403 moment proofs for the adjacent-support target
of @kamijyojapan. The facet comparison was derived jointly on W403. These results
formalize the coefficient consequences, assuming the stated coefficient identities. -/
namespace W403

private theorem odd_product {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb] <;> decide

private theorem even_product {a b : Nat} (ha : a % 2 = 0) :
    (a * b) % 2 = 0 := by
  rw [Nat.mul_mod, ha, Nat.zero_mul] <;> decide

/-- Rising-factorial subset moment, by conditioning on the head mark. -/
def moment : List Nat → Nat → Nat
  | [], _ => 1
  | w :: ws, d => moment ws d + (d * w) * moment ws (d + 1)

theorem moment_odd (weights : List Nat) (allEven : ∀ x ∈ weights, x % 2 = 0)
    (d : Nat) : moment weights d % 2 = 1 := by
  induction weights generalizing d with
  | nil => rfl
  | cons w ws ih =>
    have hw : w % 2 = 0 := allEven w (List.mem_cons_self ..)
    have he : ∀ x ∈ ws, x % 2 = 0 :=
      fun x hx => allEven x (List.mem_cons_of_mem w hx)
    have hd : (d * w) % 2 = 0 := by
      rw [Nat.mul_comm d w]
      exact even_product hw
    have hz : ((d * w) * moment ws (d + 1)) % 2 = 0 := even_product hd
    have oddTail : moment ws d % 2 = 1 := by
      apply ih <;> exact he
    rw [moment, Nat.add_mod, oddTail, hz] <;> decide

/-- The two singleton coefficients and their unique mixed coefficient are incompatible. -/
theorem atom_arithmetic (w2 w3 w4 w5 as_ at_ bs bt : Nat)
    (odd3 : w3 % 2 = 1) (odd4 : w4 % 2 = 1) (hbs : 0 < bs) (hbt : 0 < bt)
    (hs : w2 * as_ = 3 * w4 * bs) (ht : w2 * at_ = 3 * w4 * bt)
    (double : 2 * w3 * (as_ * at_) = 12 * w5 * (bs * bt)) : False := by
  have hc : ((3 * w4) * (3 * w4) * w3) * (2 * (bs * bt)) =
      (6 * w5 * (w2 * w2)) * (2 * (bs * bt)) := by
    calc
      _ = (2 * w3) * ((3 * w4 * bs) * (3 * w4 * bt)) := by ac_rfl
      _ = (2 * w3) * ((w2 * as_) * (w2 * at_)) := by rw [hs, ht]
      _ = (w2 * w2) * (2 * w3 * (as_ * at_)) := by ac_rfl
      _ = (w2 * w2) * ((2 * 6) * w5 * (bs * bt)) :=
        congrArg (fun z : Nat => (w2 * w2) * z) double
      _ = _ := by ac_rfl
  have hc' := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos hbs hbt)) hc
  have h34 : (3 * w4) % 2 = 1 := odd_product (by decide) odd4
  have left := odd_product (odd_product h34 h34) odd3
  have right : (6 * w5 * (w2 * w2)) % 2 = 0 :=
    even_product (even_product (by decide : 6 % 2 = 0))
  rw [hc'] at left
  omega

theorem distinct_atom_coefficients (C B : List Nat)
    (hC : ∀ x ∈ C, x % 2 = 0) (hB : ∀ x ∈ B, x % 2 = 0)
    (as_ at_ bs bt : Nat) (hbs : 0 < bs) (hbt : 0 < bt)
    (hs : moment C 2 * as_ = 3 * moment B 4 * bs)
    (ht : moment C 2 * at_ = 3 * moment B 4 * bt)
    (mixed : 2 * moment C 3 * (as_ * at_) = 12 * moment B 5 * (bs * bt)) :
    False :=
  atom_arithmetic _ _ _ _ _ _ _ _ (moment_odd C hC 3) (moment_odd B hB 4)
    hbs hbt hs ht mixed

/-- The order of 2 in a positive integer, extended by zero at the origin. -/
def dyadicOrder (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 0 then dyadicOrder (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem dyadicOrder_zero_iff {n : Nat} (pos : 0 < n) :
    dyadicOrder n = 0 ↔ n % 2 = 1 := by
  rw [dyadicOrder]
  split
  · omega
  · split <;> omega

/-- The transverse valuation equality cannot hold under the proven facet parities. -/
theorem transverse_parity (K J a b k j : Nat)
    (hK : K = a + k) (hJ : J = b + j) (ha : 0 < a) (hb : 0 < b)
    (hk : k % 2 = 1) (hj : j % 2 = 1)
    (full : ¬ (K % 2 = 0 ∧ J % 2 = 0)) (line : ¬ (a % 2 = 0 ∧ b % 2 = 0)) :
    (dyadicOrder K : Int) - (dyadicOrder (J + 2) : Int) ≠
      (dyadicOrder a : Int) - (dyadicOrder (b + 2) : Int) := by
  have vK := dyadicOrder_zero_iff (n := K) (by omega)
  have vJ := dyadicOrder_zero_iff (n := J + 2) (by omega)
  have va := dyadicOrder_zero_iff (n := a) ha
  have vb := dyadicOrder_zero_iff (n := b + 2) (by omega)
  intro eqv
  by_cases pe : K % 2 = 0
  · have zJ := vJ.mpr (by omega)
    have za := va.mpr (by omega)
    have nzK : dyadicOrder K ≠ 0 := fun z => by have := vK.mp z; omega
    have nzb : dyadicOrder (b + 2) ≠ 0 := fun z => by have := vb.mp z; omega
    omega
  · have zK := vK.mpr (by omega)
    have zb := vb.mpr (by omega)
    have nzJ : dyadicOrder (J + 2) ≠ 0 := fun z => by have := vJ.mp z; omega
    have nza : dyadicOrder a ≠ 0 := fun z => by have := va.mp z; omega
    omega

#print axioms moment_odd
#print axioms distinct_atom_coefficients
#print axioms transverse_parity

end W403
