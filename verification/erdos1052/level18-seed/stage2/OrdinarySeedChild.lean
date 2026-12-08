import Power53Order
import SeedChild

namespace OrdinarySeedChild

/-- At every dyadic level k=j+4, a prime seed of the pure or triple factor
cannot have successor 2 times a power of 53. The primality hypothesis is
Euclid's lemma and the binary congruence is the usual seed order bound. -/
theorem all_levels {q : Nat} (j s : Nat) (hq : 1 < q)
    (prime : ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b)
    (res : q % 2^(j+5) = 1) (seed : q ∣ (53^(2^(j+4)))^3+1) :
    q+1 ≠ 2*53^s := by
  intro eqn
  have d32 : 32 ∣ 2^(j+5) := by
    refine ⟨2^j, ?_⟩
    rw [Nat.pow_add]
    exact Nat.mul_comm _ _
  have small : q % 32 = 1 := by
    rw [← Nat.mod_mod_of_dvd q d32, res]
  let b := 2^(j+4)
  have scale : 2^(j+5) = b*2 := Nat.pow_succ 2 _
  have qr := Nat.div_add_mod q (b*2)
  rw [← scale, res, scale] at qr
  let t := q/(b*2)
  have qt : (b*2)*t + 1 = q := qr
  have swap : (b*2)*t = 2*(b*t) := by ac_rfl
  rw [swap] at qt
  have dv : b ∣ 53^s-1 := ⟨t, by omega⟩
  have ds : 2^(j+2) ∣ s := Power53Order.necessary_period (j+1) dv
  have idx : 4 * 2^(j+2) = 2^(j+4) := by
    rw [Nat.pow_add, Nat.pow_add]
    grind
  apply SeedChild.no_power_successor_of_exclusion (D := 2^(j+2)) hq
    (SeedChild.prime_order_excluded hq small prime) _ ds eqn
  rwa [idx]

/-- If the odd part of the successor is given by a list of prime factors,
at least one entry differs from 53. -/
theorem other_factor {q : Nat} (j : Nat) (hq : 1 < q)
    (prime : ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b)
    (res : q % 2^(j+5) = 1) (seed : q ∣ (53^(2^(j+4)))^3+1)
    (xs : List Nat) (factors : q+1 = 2*xs.prod) : ∃ p ∈ xs, p ≠ 53 := by
  apply Classical.byContradiction
  intro none
  have only : ∀ p ∈ xs, p = 53 := by
    intro p hp
    exact Classical.byContradiction (fun ne => none ⟨p, hp, ne⟩)
  have multiset (ys : List Nat) (hy : ∀ p ∈ ys, p = 53) : ys.prod = 53^ys.length := by
    induction ys with
    | nil => rfl
    | cons a rest ih =>
      rw [List.prod_cons, hy a (List.mem_cons_self ..),
        ih (fun p hp => hy p (List.mem_cons_of_mem a hp)), List.length_cons, Nat.pow_succ,
        Nat.mul_comm]
  exact all_levels j xs.length hq prime res seed (factors.trans (congrArg (2*·) (multiset xs only)))

end OrdinarySeedChild
