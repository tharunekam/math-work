import FleetHelpers.AllRankStarDensity
import Mathlib.Combinatorics.Enumerative.Stirling

namespace FleetHelpers.StarPartitions
open Finset FleetHelpers.StarIncidence

theorem lower_one (d j : ℕ) :
    d*d.descFactorial j = j*d.descFactorial j + d.descFactorial (j+1) := by
  rw [Nat.descFactorial_succ]
  by_cases h : j≤d
  · rw [← Nat.add_mul, Nat.add_sub_of_le h]
  · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge h)]

/-- Changing from independent repeated leaves to different leaves partitions a word by equality. -/
theorem raw (d k : ℕ) :
    d^k = ∑ j∈range (k+1), Nat.stirlingSecond k j * d.descFactorial j := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := fun j : ℕ => j*Nat.stirlingSecond k j*d.descFactorial j
    let B := fun j : ℕ => Nat.stirlingSecond k j*d.descFactorial (j+1)
    have A0 : A 0 = 0 := by simp [A]
    have Aend : A (k+1) = 0 := by simp [A,Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]
    have shift : (∑ j∈range (k+1), A j) = ∑ j∈range (k+1), A (j+1) := by
      have h := Finset.sum_range_succ' A (k+1)
      rw [Finset.sum_range_succ,Aend,A0] at h
      simpa using h
    rw [pow_succ,ih,Finset.sum_mul]
    calc
      _ = ∑ j∈range (k+1), (A j+B j) := by
        apply sum_congr rfl
        intro j _
        dsimp [A,B]
        calc
          _ = Nat.stirlingSecond k j * (d*d.descFactorial j) := by ring
          _ = _ := by rw [lower_one]; ring
      _ = ∑ j∈range (k+1), (A (j+1)+B j) := by rw [sum_add_distrib,shift,← sum_add_distrib]
      _ = _ := by
        rw [Finset.sum_range_succ' (fun j => Nat.stirlingSecond (k+1) j * d.descFactorial j)]
        simp only [Nat.stirlingSecond_succ_zero,zero_mul,add_zero]
        apply sum_congr rfl
        intro j _
        simp only [A,B,Nat.stirlingSecond_succ_succ]
        ring

/-- Recover raw codegree moments from the literal induced hypergraphs for every rank and order. -/
theorem physical {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (r k : ℕ) :
    (∑ C∈univ.powersetCard r,(leaves F C).card^k) =
      ∑ j∈range (k+1), (Nat.stirlingSecond k j*j.factorial) *
        ∑ T∈univ.powersetCard (r+j),(centres F T r j).card := by
  classical
  simp_rw [raw (k:=k)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [incidence,Finset.mul_sum]
  apply sum_congr rfl
  intro C _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc]

end FleetHelpers.StarPartitions
