import UBaseFourMass

/-! The staircase lower bound for the base-four set away from two small rows,
and for its one-element enlargement on every positive row. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

private theorem scale_thin (t a : ℕ) : Thin (4^t*a) ↔ Thin a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have eq : 4^(t+1)*a = 4*(4^t*a) := by rw [pow_succ]; ring
    rw [eq]
    constructor
    · intro h
      have hh := (thin_quarter h).1
      have hd : (4*(4^t*a))/4=4^t*a := by omega
      rw [hd] at hh
      exact ih.mp hh
    · intro h
      simpa only [Nat.add_zero] using Thin.digit (ih.mpr h) 0 (by decide)

private theorem two_distinct_rows {A : Set ℕ} {a b n : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hs : a+b=n) : 2 ≤ sumRep A n := by
  classical
  let P : Finset (ℕ × ℕ) := {(a,b),(b,a)}
  have hd : (a,b) ≠ (b,a) := fun h => hne (congrArg Prod.fst h)
  have hc : P.card = 2 := by simp [P,hd,hne]
  rw [← hc, sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [P,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hs,ha,hb⟩
  · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
      change b+a=n; omega),hb,ha⟩

private theorem row_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    sumRep A n ≤ sumRep B n := by
  simp only [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hs,ha,hb⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hs,h ha,h hb⟩

private theorem zero_exclusive : 0 ∈ U \ pairSums V shifts := by
  refine ⟨Thin.zero,?_⟩
  rintro ⟨v,_,_,⟨j,rfl⟩,he⟩
  have := pow_pos (by decide : 0 < (4:ℕ)) j
  omega

private theorem distinct_powers_exclusive {i j : ℕ} (hij : i<j) :
    4^i+4^j ∈ U \ pairSums V shifts := by
  let t := j-i-1
  have eq : j=i+t+1 := by dsimp [t]; omega
  have he : 4^i+4^j=4^i*(4*4^t+1) := by rw [eq,pow_succ,pow_add]; ring
  have hu : 4^i+4^j ∈ U := by
    rw [he]
    exact (scale_thin i _).mpr (Thin.digit (power_thin t) 1 (by decide))
  refine ⟨hu,?_⟩
  intro hb
  have hs : 4^i+4^j ∈ shifts := intersection_eq_shifts ▸ (show
    4^i+4^j ∈ U ∩ pairSums V shifts from ⟨hu,hb⟩)
  obtain ⟨k,hk⟩ := hs
  have hp := pow_pos (by decide : 0 < (4:ℕ)) i
  have hle := Nat.pow_le_pow_right (by decide : 0 < 4) hij.le
  change 4^k=4^i+4^j at hk
  by_cases hkj : k≤j
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) hkj
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j+1≤k)
    rw [pow_succ] at this
    omega

private theorem six_exclusive : 6 ∈ pairSums V shifts \ U := by
  refine ⟨⟨2,⟨1,power_thin 0,rfl⟩,4,⟨1,rfl⟩,rfl⟩,?_⟩
  intro h
  have ht := (thin_quarter h).2
  norm_num at ht

private theorem five_thin : Thin 5 := Thin.digit (power_thin 0) 1 (by decide)

private theorem twenty_six_exclusive : 26 ∈ pairSums V shifts \ U := by
  refine ⟨⟨10,⟨5,five_thin,rfl⟩,16,⟨2,rfl⟩,rfl⟩,?_⟩
  intro h
  have ht := (thin_quarter h).2
  norm_num at ht

private theorem scale_exclusive (t a : ℕ) (ha : a ∈ pairSums V shifts \ U) :
    4^t*a ∈ pairSums V shifts \ U := by
  obtain ⟨⟨_,⟨u,hu,rfl⟩,_,⟨j,rfl⟩,hs⟩,hx⟩ := ha
  refine ⟨⟨2*(4^t*u),⟨4^t*u,(scale_thin t u).mpr hu,rfl⟩,
    4^(t+j),⟨t+j,rfl⟩,?_⟩,fun h => hx ((scale_thin t a).mp h)⟩
  rw [← hs,pow_add]
  ring

private theorem two_powers_of_positive_count {n : ℕ} (h : sumRep shifts n ≠ 0) :
    ∃ i j : ℕ, 4^i+4^j=n := by
  rw [sumRep_def] at h
  obtain ⟨⟨a,b⟩,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨he,⟨i,rfl⟩,⟨j,rfl⟩⟩ := Finset.mem_filter.mp hp
  exact ⟨i,j,Finset.HasAntidiagonal.mem_antidiagonal.mp he⟩

/-- The original base-four set exceeds or attains the staircase away from 2 and 8. -/
theorem staircase_away_from_two_eight (n : ℕ) (hn : 0<n) (h₂ : n≠2) (h₈ : n≠8) :
    2*(Nat.log 4 n+1) ≤ sumRep S n := by
  have id := sumRep_union_identity U (pairSums V shifts) n
  rw [mixed_count hn,intersection_eq_shifts] at id
  change 2*(Nat.log 4 n+1) ≤ sumRep (U ∪ pairSums V shifts) n
  by_cases hz : sumRep shifts n=0
  · omega
  obtain ⟨i,j,hij⟩ := two_powers_of_positive_count hz
  have hcap := shifts_row_le_two n
  by_cases he : i=j
  · subst j
    have hi : 2≤i := by
      by_contra! h
      interval_cases i <;> norm_num at hij <;> omega
    let t := i-2
    have ht : i=t+2 := by dsimp [t]; omega
    have hrow : 4^t*6+4^t*26=n := by rw [← hij,ht,pow_add]; ring
    have hp := pow_pos (by decide : 0<(4:ℕ)) t
    have hc := two_distinct_rows (scale_exclusive t 6 six_exclusive)
      (scale_exclusive t 26 twenty_six_exclusive) (by omega) hrow
    omega
  · have hx : n ∈ U \ pairSums V shifts := by
      rcases lt_or_gt_of_ne he with h | h
      · exact hij ▸ distinct_powers_exclusive h
      · rw [Nat.add_comm] at hij
        exact hij ▸ distinct_powers_exclusive h
    have hc := two_distinct_rows zero_exclusive hx (by omega : 0≠n) (Nat.zero_add n)
    omega

/-- Adjoining 2 repairs both small rows while preserving all existing representations. -/
def repaired : Set ℕ := insert 2 S

theorem staircase_all_repaired (n : ℕ) (hn : 0<n) :
    2*(Nat.log 4 n+1) ≤ sumRep repaired n := by
  have hsub : S ⊆ repaired := fun _ ha => Or.inr ha
  have h2 : 2 ∈ repaired := Or.inl rfl
  by_cases hs2 : n=2
  · subst n
    have hz : 0 ∈ repaired := hsub (Or.inl Thin.zero)
    exact two_distinct_rows hz h2 (by decide) rfl
  by_cases hs8 : n=8
  · subst n
    have h3 : 3 ∈ repaired := hsub (Or.inr
      ⟨2,⟨1,power_thin 0,rfl⟩,1,⟨0,rfl⟩,rfl⟩)
    have h5 : 5 ∈ repaired := hsub (Or.inl five_thin)
    have h6 : 6 ∈ repaired := hsub (Or.inr six_exclusive.1)
    let P : Finset (ℕ × ℕ) := {(2,6),(6,2),(3,5),(5,3)}
    have hnP : 2*(Nat.log 4 8+1)=P.card := by decide
    rw [hnP,sumRep_def]
    apply Finset.card_le_card
    intro p hp
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,h2,h6⟩
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,h6,h2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,h3,h5⟩
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,h5,h3⟩
  exact (staircase_away_from_two_eight n hn hs2 hs8).trans (row_mono hsub n)

private def smallPoints : Finset ℕ := {0,1,3,4,5,6}

private theorem small_mem (x : ℕ) (hx : x≤8) : x ∈ S ↔ x ∈ smallPoints := by
  constructor
  · rintro (hu | ⟨_,⟨u,hu,rfl⟩,_,⟨j,rfl⟩,he⟩)
    · have hd := (thin_quarter hu).2
      have hd' := (thin_quarter (thin_quarter hu).1).2
      simp only [smallPoints,Finset.mem_insert,Finset.mem_singleton]
      omega
    · have hj : j<2 := by
        by_contra! hj
        have hp := Nat.pow_le_pow_right (by decide : 0 < 4) hj
        norm_num at hp
        omega
      have hd := (thin_quarter hu).2
      simp only [smallPoints,Finset.mem_insert,Finset.mem_singleton]
      interval_cases j <;> norm_num at he <;> omega
  · simp only [smallPoints,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl Thin.zero
    · exact Or.inl (power_thin 0)
    · exact Or.inr ⟨2,⟨1,power_thin 0,rfl⟩,1,⟨0,rfl⟩,rfl⟩
    · exact Or.inl (power_thin 1)
    · exact Or.inl five_thin
    · exact Or.inr six_exclusive.1

private theorem sumRep_small (n : ℕ) (hn : n≤8) : sumRep S n =
    ((Finset.HasAntidiagonal.antidiagonal n).filter fun p =>
      p.1 ∈ smallPoints ∧ p.2 ∈ smallPoints).card := by
  rw [sumRep_def]
  apply congrArg Finset.card
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨hs,ha,hb⟩
    exact ⟨hs,(small_mem a (by omega)).mp ha,(small_mem b (by omega)).mp hb⟩
  · rintro ⟨hs,ha,hb⟩
    exact ⟨hs,(small_mem a (by omega)).mpr ha,(small_mem b (by omega)).mpr hb⟩

/-- The two deficient rows each miss the staircase by exactly one. -/
theorem sharp_small_counts : sumRep S 2 = 1 ∧ sumRep S 8 = 3 := by
  constructor
  · rw [sumRep_small 2 (by decide)]
    decide
  · rw [sumRep_small 8 (by decide)]
    decide

theorem below_staircase_iff (n : ℕ) (hn : 0<n) :
    sumRep S n < 2*(Nat.log 4 n+1) ↔ n=2 ∨ n=8 := by
  constructor
  · intro h
    by_contra! hbad
    have hle := staircase_away_from_two_eight n hn hbad.1 hbad.2
    omega
  · rintro (rfl | rfl)
    · rw [sharp_small_counts.1]
      decide
    · rw [sharp_small_counts.2]
      decide

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.staircase_away_from_two_eight
#print axioms Erdos66Certificates.BaseFour.staircase_all_repaired
#print axioms Erdos66Certificates.BaseFour.below_staircase_iff
