import PrimeCuts
import Mathlib.Algebra.BigOperators.Associated

namespace WilsonCRT
open Finset

private theorem conflict_on_consecutive {p z : ℕ} (hp : p.Prime)
    (h0 : p ∣ z) (h1 : p ∣ z+1) : False := by
  have h := Nat.dvd_sub h1 h0
  rw [show z+1-z=1 by omega] at h
  exact hp.not_dvd_one h

private theorem shared_excludes_one {p u v : ℕ} (hp : p.Prime)
    (h : (p ∣ u ∧ p ∣ v) ∨ (p ∣ u+1 ∧ p ∣ v+1)) :
    ¬ (u+1=v ∨ v+1=u) := by
  rintro (rfl | rfl)
  · rcases h with h | h <;> exact conflict_on_consecutive hp h.1 h.2
  · rcases h with h | h <;> exact conflict_on_consecutive hp h.2 h.1

/-- Increasing cut indices advance every prime coordinate by either zero or
one. All cut values lie in [0,D), and no two share a value or are neighbors. -/
theorem ordered_root_family {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ)
    (card : S.card=n) (prime : ∀ p ∈ S,p.Prime) :
    ∃ x : ℕ → ℕ, (∀ j ≤ n,x j<∏ p ∈ S,p) ∧
      ∀ i j : ℕ, i < j → j ≤ n → x i ≠ x j ∧ ¬(x i+1=x j ∨ x j+1=x i) ∧
        (∀ p ∈ S,x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) := by
  classical
  let D := ∏ p ∈ S,p
  obtain ⟨rank,x,_,onto,bounds,xzero,xlast,coords⟩ := prime_cut_family hn S card prime
  have Dfour : 4 ≤ D := by
    have hp : (2:ℕ)^S.card ≤ D := Finset.pow_card_le_prod S id 2 (fun p hp => (prime p hp).two_le)
    rw [card] at hp
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hp
  have distinguish {i j : ℕ} (hij : i < j) (hj : j ≤ n) : x i ≠ x j := by
    obtain ⟨p,hp,hr⟩ := onto i (by omega)
    have hi := (coords i (by omega) p hp).2 (by omega)
    have hj' := (coords j hj p hp).1 (by omega)
    intro eq
    rw [←eq] at hj'
    exact conflict_on_consecutive (prime p hp) hj' hi
  have separated {u v : ℕ} (huv : u < v) (hv : v ≤ n) :
      ¬ (x u+1=x v ∨ x v+1=x u) := by
    by_cases zero : u=0
    · by_cases last : v=n
      · rw [zero,last,xzero,xlast]
        change ¬ (D-1+1=0 ∨ 0+1=D-1)
        omega
      · obtain ⟨p,hp,hr⟩ := onto v (by omega)
        exact shared_excludes_one (prime p hp) (Or.inr
          ⟨(coords u (by omega) p hp).2 (by omega),(coords v hv p hp).2 (by omega)⟩)
    · obtain ⟨p,hp,hr⟩ := onto 0 (by omega)
      exact shared_excludes_one (prime p hp) (Or.inl
        ⟨(coords u (by omega) p hp).1 (by omega),(coords v hv p hp).1 (by omega)⟩)
  refine ⟨x,bounds,?_⟩
  intro i j lt hj
  refine ⟨distinguish lt hj,separated lt hj,?_⟩
  intro p hp
  by_cases h : rank p < i
  · left
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).1 h)
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).1 (by omega))
    exact b.trans a.symm
  by_cases s : rank p < j
  · right
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).2 (by omega))
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).1 s)
    exact b.trans a.symm
  · left
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).2 (by omega))
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).2 (by omega))
    exact Nat.ModEq.add_right_cancel' 1 (b.trans a.symm)

/-- A forward CRT step simultaneously good at the selected primes supplies
a positive consecutive-product witness no larger than its ordinary distance. -/
theorem witness_of_good_step (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime)
    {u v : ℕ} (ne : u ≠ v) (sep : ¬(u+1=v ∨ v+1=u))
    (good : ∀ p ∈ S, v ≡ u [MOD p] ∨ v ≡ u+1 [MOD p]) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ max (v-u) (u-v) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  have primes : ∀ p ∈ S,Prime p := fun p hp => Nat.prime_iff.mp (prime p hp)
  rcases lt_or_gt_of_ne ne with lt | gt
  · have far : 2 ≤ v-u := by omega
    refine ⟨v-u-1,by omega,(show v-u-1 ≤ v-u by omega).trans (le_max_left _ _),?_⟩
    apply Finset.prod_primes_dvd _ primes
    intro p hp
    rcases good p hp with same | succ
    · apply dvd_mul_of_dvd_right
      rw [show v-u-1+1=v-u by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp same.symm
    · apply dvd_mul_of_dvd_left
      rw [show v-u-1=v-(u+1) by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp succ.symm
  · refine ⟨u-v,by omega,le_max_right _ _,?_⟩
    apply Finset.prod_primes_dvd _ primes
    intro p hp
    rcases good p hp with same | succ
    · exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' (by omega)).mp same) _
    · apply dvd_mul_of_dvd_right
      rw [show u-v+1=(u+1)-v by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp succ

#print axioms ordered_root_family
#print axioms witness_of_good_step
end WilsonCRT
