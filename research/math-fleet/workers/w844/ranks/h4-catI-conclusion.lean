section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI2
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size2342 : (primes 2342).length = 347 := by decide +kernel
theorem pi2342 : Nat.primeCounting 2342 = 347 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2342
theorem card_S : (Sset 2343 31110).card = 3003 := by
  have h1 : Sset 2343 31110 = Nat.primesLE 31110 \ Nat.primesLE 2342 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 2342 ⊆ Nat.primesLE 31110 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi31110, pi2342]
theorem catI_exact : (∑ r ∈ Sset 2343 31110, Inner r (31110 + 1) 31110 30110134441897) = (-97253575919 : ℤ) := by
  have hU := QI_final H2EI2.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 30110134441897 / r / p ≤ 30110134441897 / 2343 / 2343 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (30110134441897 / r / p + 1) / 2 ≤ 2742446 := by
      have h2 : 30110134441897 / 2343 / 2343 = 5484892 := by decide
      omega
    omega)
  have hc := catI (x := 30110134441897) (y := 31110) (Re := 2343) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi31110] at hc
  have hq := sq_sum 3003 357 3350
  have hU' := (Int.natCast_modEq_iff (n := 0)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 3003, (k : ℤ) * ((k : ℤ) + 357 + 1 - 3350)) = Q at hc hq
  generalize (∑ r ∈ Sset 2343 31110, ∑ p ∈ Pset r 31110, (Fc 2400 (tt 30110134441897 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI2
end
