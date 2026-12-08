import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.Basic
import OrdinarySeedChild
import SeedOrder

/-! An odd prime divisor of the level-k seed product has an ordinary odd successor. -/
namespace PrimeSeedChild

/-- For k = j + 4, every odd prime factor q of (53^(2^k))^3 + 1
supplies an odd prime other than 53 through q + 1. -/
theorem exists_ordinary_successor {q : Nat} (j : Nat) (prime : q.Prime) (odd : q ≠ 2)
    (seed : q ∣ (53^(2^(j+4)))^3+1) :
    ∃ r : Nat, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ q+1 := by
  have large : 2 < q := by
    have bound := prime.two_le
    omega
  have baseDiv : 53 ∣ 53^(2^(j+4)) := by
    have h := Nat.pow_dvd_pow 53 (show 1 ≤ 2^(j+4) from Nat.two_pow_pos _)
    simpa only [Nat.pow_one] using h
  have cubeDiv : 53^(2^(j+4)) ∣ (53^(2^(j+4)))^3 := by
    have h := Nat.pow_dvd_pow (53^(2^(j+4))) (show 1 ≤ 3 by decide)
    simpa only [Nat.pow_one] using h
  have not53 : ¬ q ∣ 53 := by
    intro h
    exact prime.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_trans h (Nat.dvd_trans baseDiv cubeDiv))).mp seed)
  have cop : (53^3 : Nat).Coprime q :=
    (prime.coprime_iff_not_dvd.mpr (fun h => not53 (prime.dvd_of_dvd_pow h))).symm
  have flt := Nat.ModEq.pow_card_sub_one_eq_one prime cop
  change (53^3)^(q-1) % q = 1 % q at flt
  rw [Nat.mod_eq_of_lt (show 1 < q by omega)] at flt
  have res := SeedOrder.cube_seed_residue (k := j+4) large seed flt
  have four : 4 ∣ 2^(j+5) := Nat.pow_dvd_pow 2 (show 2 ≤ j+5 by omega)
  have r4 : q % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd q four, res]
  let half := (q+1)/2
  have nonzero : half ≠ 0 := by dsimp [half]; omega
  have oddHalf : ¬ 2 ∣ half := by dsimp [half]; omega
  have pair : q+1 = 2*half := by dsimp [half]; omega
  have prod : q+1 = 2*half.primeFactorsList.prod := by
    rw [Nat.prod_primeFactorsList nonzero]
    exact pair
  obtain ⟨r, mem, ne53⟩ := OrdinarySeedChild.other_factor j (by omega)
    (fun _ _ h => prime.dvd_mul.mp h) res seed half.primeFactorsList prod
  have rd : r ∣ half := Nat.dvd_of_mem_primeFactorsList mem
  have ne2 : r ≠ 2 := fun eqn => oddHalf (eqn ▸ rd)
  have hd : half ∣ q+1 := ⟨2, pair.trans (Nat.mul_comm 2 half)⟩
  exact ⟨r, Nat.prime_of_mem_primeFactorsList mem, ne2, ne53, Nat.dvd_trans rd hd⟩

end PrimeSeedChild
