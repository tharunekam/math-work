import FormalConjectures.ErdosProblems.«66»

/-! Mixed ordered representations and their exact contribution to the representation
function of a union, including the correction for the intersection. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates

/-- Ordered pairs whose first and second coordinates belong to the indicated sets. -/
noncomputable def mixed (B C : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.1 ∈ B ∧ p.2 ∈ C).card

private theorem mixed_self (B : Set ℕ) (n : ℕ) : mixed B B n = sumRep B n := by
  classical
  simp only [mixed, sumRep_def]

theorem mixed_comm (B C : Set ℕ) (n : ℕ) : mixed B C n = mixed C B n := by
  classical
  let hits (U V : Set ℕ) := (Finset.HasAntidiagonal.antidiagonal n).filter
    fun p => p.1 ∈ U ∧ p.2 ∈ V
  have hm (U V : Set ℕ) (a b : ℕ) : (a,b) ∈ hits U V ↔ a+b=n ∧ a∈U ∧ b∈V := by
    simp only [hits, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  have hswap : hits C B = (hits B C).image Prod.swap := by
    ext ⟨a,b⟩
    constructor
    · intro hp
      obtain ⟨hs,ha,hb⟩ := (hm C B a b).mp hp
      exact Finset.mem_image.mpr ⟨(b,a),(hm B C b a).mpr ⟨by omega,hb,ha⟩,rfl⟩
    · intro hp
      obtain ⟨⟨b',a'⟩,hq,he⟩ := Finset.mem_image.mp hp
      have ha : a'=a := congrArg Prod.fst he
      have hb : b'=b := congrArg Prod.snd he
      obtain ⟨hs,hb',ha'⟩ := (hm B C b' a').mp hq
      subst a'
      subst b'
      exact (hm C B a b).mpr ⟨by omega,ha',hb'⟩
  have hinj : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := fun _ _ he =>
    Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  change (hits B C).card = (hits C B).card
  rw [hswap, Finset.card_image_of_injective _ hinj]

private theorem mixed_sum (B C : Set ℕ) (n : ℕ) :
    mixed B C n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (if p.1 ∈ B ∧ p.2 ∈ C then 1 else 0) := by
  classical
  simp [mixed]

/-- The exact error in twice the mixed count consists of the two difference-set
counts, offset by the representations inside the intersection. -/
theorem sumRep_union_identity (B C : Set ℕ) (n : ℕ) :
    sumRep (B ∪ C) n + sumRep (B ∩ C) n =
      2 * mixed B C n + sumRep (B \ C) n + sumRep (C \ B) n := by
  classical
  have h : mixed (B ∪ C) (B ∪ C) n + mixed (B ∩ C) (B ∩ C) n =
      (mixed B C n + mixed C B n) + mixed (B \ C) (B \ C) n + mixed (C \ B) (C \ B) n := by
    simp only [mixed_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases a ∈ B <;> by_cases a ∈ C <;> by_cases b ∈ B <;> by_cases b ∈ C <;> simp_all
  rw [mixed_comm C B] at h
  simp only [mixed_self] at h
  omega

theorem twice_mixed_le_union_add_inter (B C : Set ℕ) (n : ℕ) :
    2 * mixed B C n ≤ sumRep (B ∪ C) n + sumRep (B ∩ C) n := by
  have h := sumRep_union_identity B C n
  omega

theorem sumRep_union_of_no_self_pairs (B C : Set ℕ) (n : ℕ)
    (hB : sumRep B n = 0) (hC : sumRep C n = 0) :
    sumRep (B ∪ C) n = 2 * mixed B C n := by
  classical
  have mono (U V : Set ℕ) (hu : U ⊆ V) : sumRep U n ≤ sumRep V n := by
    simp only [sumRep_def]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,hu h₁,hu h₂⟩
  have hI := mono (B ∩ C) B Set.inter_subset_left
  have hP := mono (B \ C) B (fun _ h => h.1)
  have hQ := mono (C \ B) C (fun _ h => h.1)
  have h := sumRep_union_identity B C n
  omega

end Erdos66Certificates

#print axioms Erdos66Certificates.mixed_comm
#print axioms Erdos66Certificates.sumRep_union_identity
#print axioms Erdos66Certificates.twice_mixed_le_union_add_inter
#print axioms Erdos66Certificates.sumRep_union_of_no_self_pairs
