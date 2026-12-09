import ShortGap
import PrimeCuts

namespace WilsonCRT
open Finset

private theorem no_common_prime_on_neighbors {p z : ℕ} (hp : p.Prime)
    (h0 : p ∣ z) (h1 : p ∣ z+1) : False := by
  have h := Nat.dvd_sub h1 h0
  rw [show z+1-z=1 by omega] at h
  exact hp.not_dvd_one h

private theorem shared_coordinate_excludes_gap_one {p u v : ℕ} (hp : p.Prime)
    (h : (p ∣ u ∧ p ∣ v) ∨ (p ∣ u+1 ∧ p ∣ v+1)) :
    ¬ (u+1=v ∨ v+1=u) := by
  rintro (rfl | rfl)
  · rcases h with h | h <;> exact no_common_prime_on_neighbors hp h.1 h.2
  · rcases h with h | h <;> exact no_common_prime_on_neighbors hp h.2 h.1

/-- A squarefree product D of n ≥ 2 primes supplies a positive consecutive-product
witness r with n*r ≤ D-1.  The differences between ordered CRT cuts carry a
single sign on every changed prime coordinate. -/
theorem short_prime_product_witness {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ)
    (card : S.card=n) (prime : ∀ p ∈ S, p.Prime) :
    ∃ r : ℕ, 1 ≤ r ∧ n*r ≤ (∏ p ∈ S,p)-1 ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  classical
  let D := ∏ p ∈ S,p
  obtain ⟨rank,x,hRank,onto,bounds,xzero,xlast,coords⟩ := prime_cut_family hn S card prime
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
    exact no_common_prime_on_neighbors (prime p hp) hj' hi
  let imgs := (Finset.range (n+1)).image x
  have hinj : Set.InjOn x (Finset.range (n+1) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact distinguish lt (by omega) he
    · exact distinguish gt (by omega) he.symm
  have hcard : imgs.card=n+1 := (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  have inside : ∀ a ∈ imgs, a < D := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact bounds i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  obtain ⟨a,ha,b,hb,hab,hbound⟩ := short_gap_of_card_succ imgs (by omega : 0 < n) hcard inside
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ne : i ≠ j := by
    intro e
    subst j
    omega
  have separated {u v : ℕ} (huv : u < v) (hv : v ≤ n) :
      ¬ (x u+1=x v ∨ x v+1=x u) := by
    by_cases zero : u=0
    · by_cases last : v=n
      · rw [zero,last,xzero,xlast]
        change ¬ (D-1+1=0 ∨ 0+1=D-1)
        omega
      · obtain ⟨p,hp,hr⟩ := onto v (by omega)
        exact shared_coordinate_excludes_gap_one (prime p hp) (Or.inr
          ⟨(coords u (by omega) p hp).2 (by omega),(coords v hv p hp).2 (by omega)⟩)
    · obtain ⟨p,hp,hr⟩ := onto 0 (by omega)
      exact shared_coordinate_excludes_gap_one (prime p hp) (Or.inl
        ⟨(coords u (by omega) p hp).1 (by omega),(coords v hv p hp).1 (by omega)⟩)
  have hg : 2 ≤ x j-x i := by
    by_contra! small
    have eq : x i+1=x j := by omega
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (separated lt hj') (Or.inl eq)
    · exact (separated gt hi') (Or.inr eq)
  have patterns {u v : ℕ} (huv : u < v) (hv : v ≤ n) (p : ℕ) (hp : p ∈ S) :
      (p ∣ x u ∧ p ∣ x v) ∨ (p ∣ x u+1 ∧ p ∣ x v) ∨ (p ∣ x u+1 ∧ p ∣ x v+1) := by
    by_cases hl : rank p < u
    · exact Or.inl ⟨(coords u (by omega) p hp).1 hl,(coords v hv p hp).1 (by omega)⟩
    by_cases hm : rank p < v
    · exact Or.inr (Or.inl ⟨(coords u (by omega) p hp).2 (by omega),(coords v hv p hp).1 hm⟩)
    · exact Or.inr (Or.inr ⟨(coords u (by omega) p hp).2 (by omega),(coords v hv p hp).2 (by omega)⟩)
  have signs : (∀ p ∈ S, p ∣ x j-x i ∨ p ∣ (x j-x i)+1) ∨
      (∀ p ∈ S, p ∣ x j-x i ∨ p ∣ (x j-x i)-1) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · right
      intro p hp
      rcases patterns lt hj' p hp with h | h | h
      · exact Or.inl (Nat.dvd_sub h.2 h.1)
      · right
        rw [show x j-x i-1 = x j-(x i+1) by omega]
        exact Nat.dvd_sub h.2 h.1
      · left
        rw [show x j-x i = (x j+1)-(x i+1) by omega]
        exact Nat.dvd_sub h.2 h.1
    · left
      intro p hp
      rcases patterns gt hi' p hp with h | h | h
      · exact Or.inl (Nat.dvd_sub h.1 h.2)
      · right
        rw [show x j-x i+1 = (x j+1)-x i by omega]
        exact Nat.dvd_sub h.1 h.2
      · left
        rw [show x j-x i = (x j+1)-(x i+1) by omega]
        exact Nat.dvd_sub h.1 h.2
  obtain ⟨r,hr,small,divides⟩ := signed_gap_witness S prime (x j-x i) hg signs
  exact ⟨r,hr,(Nat.mul_le_mul_left n small).trans hbound,divides⟩

#print axioms short_prime_product_witness
end WilsonCRT
