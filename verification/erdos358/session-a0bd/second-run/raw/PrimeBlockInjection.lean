import Mathlib

/-! Lower bounds on the number of short blocks of consecutive odd primes.
The endpoint indexed by `Nat.primeCounting' p` is the cut just after the prime
`p`, since the cumulative sum uses the prime enumeration starting at index one.
Distinct endpoint primes and positive lengths identify distinct pairs of cuts. -/

namespace Erdos358PrimeBlocks

open Finset

noncomputable def total (b : ℕ) : ℕ := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)

noncomputable def blocks (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range x) ×ˢ (range x)).filter fun q => q.1 < q.2 ∧ total q.2 - total q.1 < x

/-- Every term of an interval ending at the prime `p` is at most `p`. -/
theorem weight_le_endpoint {p a : ℕ} (hp : p.Prime) (ha : a ≤ Nat.primeCounting' p) :
    total (Nat.primeCounting' p) - total a ≤ (Nat.primeCounting' p - a) * p := by
  have he : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have hsum := sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i+1)) ha
  change total a + _ = total (Nat.primeCounting' p) at hsum
  have hbound : (∑ i ∈ Ico a (Nat.primeCounting' p), Nat.nth Nat.Prime (i+1)) ≤
      ∑ _i ∈ Ico a (Nat.primeCounting' p), p := by
    apply sum_le_sum
    intro i hi
    have h := (mem_Ico.mp hi).2
    exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show i+1 ≤ Nat.primeCounting' p by omega)).trans he.le
  calc
    total (Nat.primeCounting' p)-total a =
        ∑ i ∈ Ico a (Nat.primeCounting' p), Nat.nth Nat.Prime (i+1) := by
      rw [←hsum,Nat.add_sub_cancel_left]
    _ ≤ _ := by simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_id] using hbound

/-- A prime endpoint and any allowable positive length give a short registered block. -/
theorem endpoint_mem {p x j : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hj : 0 < j) (hl : j ≤ (x-1)/p) (he : j ≤ Nat.primeCounting' p) :
    (Nat.primeCounting' p - j, Nat.primeCounting' p) ∈ blocks x := by
  have heq : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have hcut := Nat.add_two_le_nth_prime (Nat.primeCounting' p)
  rw [heq] at hcut
  have hx : 0 < x := hp.pos.trans_le hpx
  have hab : Nat.primeCounting' p - j < Nat.primeCounting' p := by omega
  have hdiff : Nat.primeCounting' p - (Nat.primeCounting' p - j) = j := by omega
  have hweight := weight_le_endpoint hp (Nat.sub_le (Nat.primeCounting' p) j)
  rw [hdiff] at hweight
  have hjp : j*p ≤ x-1 :=
    (Nat.mul_le_mul_right p hl).trans (Nat.div_mul_le_self (x-1) p)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
    hab, by change total (Nat.primeCounting' p) - total (Nat.primeCounting' p-j) < x; omega⟩

/-- Sum the complete range of lengths by injecting each (prime, length) into its cut pair. -/
theorem sum_div_le_card (S : Finset ℕ) (x : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hpx : ∀ p ∈ S, p ≤ x)
    (hpred : ∀ p ∈ S, (x-1)/p ≤ Nat.primeCounting' p) :
    (∑ p ∈ S, (x-1)/p) ≤ (blocks x).card := by
  classical
  let source : Finset (Σ _p : ℕ, ℕ) := S.sigma fun p => range ((x-1)/p)
  let cuts (u : Σ _p : ℕ, ℕ) : ℕ × ℕ :=
    (Nat.primeCounting' u.1 - (u.2+1), Nat.primeCounting' u.1)
  calc
    (∑ p ∈ S, (x-1)/p) = source.card := by simp [source, card_sigma]
    _ ≤ (blocks x).card := by
      apply card_le_card_of_injOn cuts
      · rintro ⟨p,j⟩ h
        obtain ⟨hp,hj⟩ := mem_sigma.mp h
        have hj' : j < (x-1)/p := mem_range.mp hj
        exact endpoint_mem (hprime p hp) (hpx p hp) (Nat.succ_pos j) hj' (le_trans (show j+1 ≤ (x-1)/p from hj') (hpred p hp))
      · rintro ⟨p,j⟩ h₁ ⟨q,k⟩ h₂ h
        obtain ⟨hp,hj⟩ := mem_sigma.mp h₁
        obtain ⟨hq,hk⟩ := mem_sigma.mp h₂
        have endEq : Nat.primeCounting' p = Nat.primeCounting' q := congrArg Prod.snd h
        have same : p = q := calc
          p = Nat.nth Nat.Prime (Nat.primeCounting' p) := (Nat.nth_count (hprime p hp)).symm
          _ = Nat.nth Nat.Prime (Nat.primeCounting' q) := congrArg (Nat.nth Nat.Prime) endEq
          _ = q := Nat.nth_count (hprime q hq)
        subst q
        have startEq : Nat.primeCounting' p - (j+1) = Nat.primeCounting' p - (k+1) :=
          congrArg Prod.fst h
        have hj' : j < (x-1)/p := mem_range.mp hj
        have hk' : k < (x-1)/p := mem_range.mp hk
        have enough := hpred p hp
        have sameLength : j = k := by omega
        subst k
        rfl

end Erdos358PrimeBlocks
