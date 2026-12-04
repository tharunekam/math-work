import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiOrthogonal
import Mathlib

namespace MathFleet.W23.A401119

open scoped BigOperators

noncomputable def kasamiFrobenius (n k : ℕ) : GaloisField 2 n ≃+* GaloisField 2 n :=
  RingEquiv.ofBijective (iterateFrobenius (GaloisField 2 n) 2 k)
    ⟨(iterateFrobenius (GaloisField 2 n) 2 k).injective,
      Finite.injective_iff_surjective.mp (iterateFrobenius (GaloisField 2 n) 2 k).injective⟩

theorem kasami_frobenius_apply (n k : ℕ) (x : GaloisField 2 n) :
    kasamiFrobenius n k x = x ^ (2 ^ k) := by
  change iterateFrobenius (GaloisField 2 n) 2 k x = _
  rw [iterateFrobenius_def]

theorem kasami_frobenius_iterate (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      iterateFrobenius (GaloisField 2 n) 2 (k * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]
    simp only [kasami_frobenius_apply, iterateFrobenius_def]

theorem kasami_frobenius_iterate_pow (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      x ^ ((2 ^ k) ^ r) := by
  rw [kasami_frobenius_iterate, iterateFrobenius_def, pow_mul]

theorem kasami_frobenius_period {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[n / 2] x = x := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 n (by omega)
  have hbase (z : GaloisField 2 n) : iterateFrobenius (GaloisField 2 n) 2 n z = z := by
    rw [iterateFrobenius_def, ← hcard]
    exact FiniteField.pow_card z
  have hmultiple (t : ℕ) : iterateFrobenius (GaloisField 2 n) 2 (n * t) x = x := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, iterateFrobenius_add_apply, hbase, ih]
  have htwoN : 2 ∣ n := by simpa only [hg] using Nat.gcd_dvd_left n k
  have htwoK : 2 ∣ k := by simpa only [hg] using Nat.gcd_dvd_right n k
  obtain ⟨t, ht⟩ := htwoK
  have hdiv : 2 * (n / 2) = n := by omega
  have hkm : k * (n / 2) = n * t := by
    calc
      k * (n / 2) = (2 * t) * (n / 2) := by rw [ht]
      _ = (2 * (n / 2)) * t := by ring
      _ = n * t := by rw [hdiv]
  rw [kasami_frobenius_iterate, hkm, hmultiple]

theorem kasami_sum_four {K A : Type*} [AddCommMonoid A] (u v w z : K) (f : K → A) :
    (∑ i : Fin 4, f (![u, v, w, z] i)) = (f u + f v) + (f w + f z) := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem kasami_four_powers {K : Type*} [Field K] [CharP K 2] (d : ℕ) (u v w z : K)
    (h : u ^ d + v ^ d = w ^ d + z ^ d) :
    (∑ i : Fin 4, (![u, v, w, z] i) ^ d) = 0 := by
  rw [kasami_sum_four u v w z (fun y => y ^ d)]
  exact CharTwo.add_eq_zero.mpr h

theorem kasami_pair_sum_rigidity {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n / 2)) (u v w z : GaloisField 2 n)
    (hfirst : u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1) =
      w ^ (2 ^ k + 1) + z ^ (2 ^ k + 1))
    (hthird : u ^ ((2 ^ k) ^ 3 + 1) + v ^ ((2 ^ k) ^ 3 + 1) =
      w ^ ((2 ^ k) ^ 3 + 1) + z ^ ((2 ^ k) ^ 3 + 1)) : u + v = w + z := by
  let x : Fin 4 → GaloisField 2 n := ![u, v, w, z]
  have h1 : (∑ i, x i * kasamiFrobenius n k (x i)) = 0 := by
    simpa only [x, kasami_frobenius_apply, ← pow_succ'] using
      kasami_four_powers (2 ^ k + 1) u v w z hfirst
  have h3 : (∑ i, x i *
      (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[3] (x i)) = 0 := by
    simpa only [x, kasami_frobenius_iterate_pow, ← pow_succ'] using
      kasami_four_powers ((2 ^ k) ^ 3 + 1) u v w z hthird
  have h0 := kasami_four_coordinate_orthogonality (kasamiFrobenius n k) (n / 2) ho
    (kasami_frobenius_period hn hg) x h1 h3
  have hsq : u * u + v * v = w * w + z * z := by
    apply CharTwo.add_eq_zero.mp
    exact (kasami_sum_four u v w z (fun y => y * y)).symm.trans h0
  apply (kasamiFrobenius n 1).injective
  rw [map_add, map_add]
  simpa only [kasami_frobenius_apply, pow_one, pow_two] using hsq

end MathFleet.W23.A401119
