import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace WilsonCRT
open Finset

/-- Ordered cuts of the primes give n+1 representatives in [0,D), with adjacent cut
patterns differing by one coordinate.  The elementary endpoints avoid a CRT
uniqueness proof and are deliberately the ordinary residues D-1 and 0. -/
theorem prime_cut_family {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ) (card : S.card = n)
    (prime : ∀ p ∈ S, p.Prime) :
    ∃ rank x : ℕ → ℕ,
      (∀ p ∈ S, rank p < n) ∧
      (∀ k < n, ∃ p ∈ S, rank p = k) ∧
      (∀ j ≤ n, x j < ∏ p ∈ S, p) ∧
      x 0 = (∏ p ∈ S, p) - 1 ∧ x n = 0 ∧
      (∀ j ≤ n, ∀ p ∈ S, (rank p < j → p ∣ x j) ∧ (j ≤ rank p → p ∣ x j + 1)) := by
  classical
  let D := ∏ p ∈ S, p
  let e := Finset.equivFinOfCardEq card
  let rank (p : ℕ) : ℕ := if hp : p ∈ S then (e ⟨p,hp⟩).val else 0
  have rank_lt (p : ℕ) (hp : p ∈ S) : rank p < n := by
    simpa only [rank,dif_pos hp] using (e ⟨p,hp⟩).isLt
  have rank_onto (k : ℕ) (hk : k < n) : ∃ p ∈ S, rank p = k := by
    let u : Fin n := ⟨k,hk⟩
    let p : S := e.symm u
    refine ⟨p,p.property,?_⟩
    have he : e p = u := e.apply_symm_apply u
    simpa only [rank,dif_pos p.property] using congrArg Fin.val he
  have positive : 0 < D := Finset.prod_pos fun p hp => (prime p hp).pos
  have nz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have cop : Set.Pairwise (S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
  let pick (j p : ℕ) : ℕ := if rank p < j then 0 else D-1
  let c (j : ℕ) := Nat.chineseRemainderOfFinset (pick j) id S nz cop
  let x (j : ℕ) : ℕ := if j=0 then D-1 else if j=n then 0 else (c j).val
  have xzero : x 0 = D-1 := by simp [x]
  have xn : x n = 0 := by simp [x,show n ≠ 0 by omega]
  have high (p : ℕ) (hp : p ∈ S) : p ∣ D-1+1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ D by omega)]
    exact Finset.dvd_prod_of_mem id hp
  refine ⟨rank,x,rank_lt,rank_onto,?_,xzero,xn,?_⟩
  · intro j _
    by_cases hj : j=0
    · rw [hj,xzero]
      omega
    by_cases hlast : j=n
    · rw [hlast,xn]
      exact positive
    simpa only [x,c,D,if_neg hj,if_neg hlast,id_eq] using
      (Nat.chineseRemainderOfFinset_lt_prod (pick j) id nz cop)
  · intro j _ p hp
    by_cases hj : j=0
    · subst j
      refine ⟨by omega,fun _ => ?_⟩
      rw [xzero]
      exact high p hp
    by_cases hlast : j=n
    · subst j
      refine ⟨fun _ => ?_,?_⟩
      · rw [xn]
        exact dvd_zero p
      · have := rank_lt p hp
        omega
    have residue : x j ≡ pick j p [MOD p] := by
      simpa only [x,if_neg hj,if_neg hlast,id_eq] using (c j).property p hp
    constructor
    · intro lt
      apply Nat.modEq_zero_iff_dvd.mp
      simpa only [pick,if_pos lt] using residue
    · intro le
      have h : x j ≡ D-1 [MOD p] := by
        simpa only [pick,if_neg (Nat.not_lt.mpr le)] using residue
      exact Nat.modEq_zero_iff_dvd.mp ((h.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr (high p hp)))

#print axioms prime_cut_family
end WilsonCRT
