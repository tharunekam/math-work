import FivePacking
import FiveSites
import FinsetAccounting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset AdditiveCombinatorics
open Erdos28.FiveRows Erdos28.FinsetCollision
open Erdos28.FivePacking (Five centeredDot C)
open scoped BigOperators

namespace Erdos28.FiniteFive

/-- Gram control is supplied for the lower triangle of the 329-point prefix. -/
def PairBound (f : ℕ → Five ℕ) : Prop :=
  ∀ a b : ℕ, a < 329 → b ≤ a →
    centeredDot (f a) (f b) ≤ weight (a-b) - 10474637 - phase (a+b) + 5926

private theorem coordinate_nonnegative (T : Finset ℕ) (g : ℕ → ℤ) :
    0 ≤ ∑ p ∈ T ×ˢ T, g p.1 * g p.2 := by
  calc
    0 ≤ (∑ a ∈ T, g a)^2 := sq_nonneg _
    _ = _ := by
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Every centered coordinate contributes a square of an integer sum. -/
private theorem gram_nonnegative (T : Finset ℕ) (f : ℕ → Five ℕ) :
    0 ≤ ∑ p ∈ T ×ˢ T, centeredDot (f p.1) (f p.2) := by
  let g (projection : Five ℕ → ℕ) (n : ℕ) : ℤ := (projection (f n) : ℤ) - (C : ℤ)
  change 0 ≤ ∑ p ∈ T ×ˢ T,
    g Five.a p.1 * g Five.a p.2 + g Five.b p.1 * g Five.b p.2 +
    g Five.c p.1 * g Five.c p.2 + g Five.d p.1 * g Five.d p.2 +
    g Five.e p.1 * g Five.e p.2
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (coordinate_nonnegative T (g Five.a)) (coordinate_nonnegative T (g Five.b)))
    (coordinate_nonnegative T (g Five.c))) (coordinate_nonnegative T (g Five.d)))
    (coordinate_nonnegative T (g Five.e))

private theorem gram_at (f : ℕ → Five ℕ) (pairs : PairBound f)
    (a b : ℕ) (ha : a ≤ 328) (hb : b ≤ 328) :
    centeredDot (f a) (f b) ≤
      weight ((a : ℤ) - (b : ℤ)).natAbs - 10474637 - phase (a+b) + 5926 := by
  by_cases h : b ≤ a
  · have he : (a : ℤ)-(b : ℤ) = ((a-b : ℕ) : ℤ) := (Int.ofNat_sub h).symm
    rw [he]
    exact pairs a b (by omega) h
  · have h' : a ≤ b := by omega
    have he : (a : ℤ)-(b : ℤ) = -((b-a : ℕ) : ℤ) := by
      rw [Int.ofNat_sub h']
      ring
    have symm_dot : centeredDot (f a) (f b) = centeredDot (f b) (f a) := by
      unfold centeredDot
      ring
    rw [he, Int.natAbs_neg, symm_dot, Nat.add_comm a b]
    exact pairs b a (by omega) h'

private theorem rangeToList (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  rw [← List.toFinset_range n]
  exact List.sum_toFinset f List.nodup_range

private theorem biasBridge (f : ℕ → ℤ) : (∑ s ∈ Finset.Iic 656, f s) =
    ((List.range 657).map f).sum := by
  rw [← Nat.range_succ_eq_Iic 656, rangeToList]

private theorem chargeBridge (f : ℕ → ℤ) : (∑ h ∈ Finset.Icc 1 328, f (h-1)) =
    ((List.range 328).map f).sum := by
  have e : Finset.Icc (1 : ℕ) 328 = Finset.Ico 1 329 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  change (∑ i ∈ Finset.range 328, f (1+i-1)) = _
  have eq (i : ℕ) : 1+i-1=i := by omega
  simp only [eq]
  exact rangeToList 328 f

theorem contradiction_of_accounts (f : ℕ → Five ℕ) (pairs : PairBound f) (T : Finset ℕ)
    (bound : ∀ a ∈ T, a ≤ 328) (hk : 54 ≤ T.card)
    (admissible : ∀ s ≤ 656, allowed s (sumRep (T : Set ℕ) s) = true)
    (rcap : ∀ s ≤ 656, sumRep (T : Set ℕ) s ≤ 7) : False := by
  classical
  let R := fun s => sumRep (T : Set ℕ) s
  let D := fun h : ℕ => differenceRep T (h : ℤ)
  let k : ℤ := T.card
  let I : Finset ℕ := Finset.Iic 656
  let J : Finset ℕ := Finset.Icc 1 328
  let E : ℤ := ∑ s ∈ I, (R s : ℤ)^2
  let lr : ℤ := ∑ s ∈ I, phase s * (R s : ℤ)
  let wd : ℤ := ∑ h ∈ J, weight h * (D h : ℤ)
  obtain ⟨mass, parity, energy, posSum, diffSum⟩ := integerCore T 328 bound
  have hm : (∑ s ∈ I, (R s : ℤ)) = k^2 := by
    dsimp only [I, R, k]
    first
    | simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ℤ)) mass
    | exact_mod_cast mass
  have hp : (∑ s ∈ I, ((R s % 2 : ℕ) : ℤ)) = k := by
    dsimp only [I, R, k]
    first
    | simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) parity
    | exact_mod_cast parity
  have he : E = k^2 + 2*∑ h ∈ J, (D h : ℤ)^2 := by
    dsimp only [E, I, R, k, J, D]
    first
    | simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        using congrArg (fun n : ℕ => (n : ℤ)) energy
    | exact_mod_cast energy
  have hs : (∑ p ∈ T ×ˢ T, phase (p.1+p.2)) = lr := posSum phase
  have hd : (∑ p ∈ T ×ˢ T, weight ((p.1:ℤ)-(p.2:ℤ)).natAbs) = k*weight 0 + 2*wd := diffSum weight
  have countConst (b : ℤ) : (∑ _p ∈ T ×ˢ T, b) = k^2*b := by
    simp [k, Finset.card_product, sq, mul_assoc]
  have gy := Finset.sum_le_sum (s := T ×ˢ T)
    (fun p hp => gram_at f pairs p.1 p.2 (bound _ (Finset.mem_product.mp hp).1)
                                (bound _ (Finset.mem_product.mp hp).2))
  have gy' := le_trans (gram_nonnegative T f) gy
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hd, hs, countConst] at gy'
  have w0 : weight 0 = 21022263 := totals.2.2
  rw [w0] at gy'
  have first : (10474637-5926)*k^2-21022263*k+lr ≤ 2*wd := by linarith only [gy']
  have costs : (∑ h ∈ J, charge (h-1)) = 7544502462 := by
    dsimp only [J]
    exact (chargeBridge charge).trans totals.2.1
  have minima : (∑ s ∈ I, bias s) = -7597760125 := by
    dsimp only [I]
    exact (biasBridge bias).trans totals.1
  have localD : ∀ h ∈ J, weight h * (D h : ℤ) ≤ 1048576*(D h : ℤ)^2 + charge (h-1) := by
    intro h hh
    have mem := Finset.mem_Icc.mp hh
    have ih : h-1+1=h := by omega
    have u := charge_bound (h-1) (D h : ℤ)
    rw [ih] at u
    nlinarith only [u]
  have dc := Finset.sum_le_sum localD
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, costs] at dc
  change wd ≤ _ at dc
  have ge : (1048576+10474637-5926)*k^2-21022263*k+lr-2*7544502462 ≤ 1048576*E := by linarith only [first, dc, he]
  have localR : ∀ s ∈ I, bias s ≤
      6291456*(R s : ℤ) + 11879985*((R s % 2 : ℕ) : ℤ) - 1048576*(R s : ℤ)^2
        + phase s*(R s : ℤ) - 3173496*(R s : ℤ) := by
    intro s hs'
    have hss : s ≤ 656 := Finset.mem_Iic.mp hs'
    have u := bias_bound s (R s) (by omega) (by have := rcap s hss; dsimp [R]; omega) (admissible s hss)
    nlinarith only [u]
  have rc := Finset.sum_le_sum localR
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hm, hp, minima] at rc
  change -7597760125 ≤ 6291456*k^2+11879985*k-1048576*E+lr-3173496*k^2 at rc
  have nonpos : 8399327*k^2-32902248*k-22686765049 ≤ 0 := by linarith only [ge, rc]
  have hk' : 54 ≤ k := by
    dsimp only [k]
    exact_mod_cast hk
  have large : 0 ≤ (k-54)*(8399327*(k+54)-32902248) :=
    mul_nonneg (by linarith only [hk']) (by linarith only [hk'])
  nlinarith only [large, nonpos]

end Erdos28.FiniteFive
