import DyadicCount
import MixedComplements
import MixedUnion

/-! Exact ordered counts away from two self-sums, and the diagonal parity
obstruction to any proposed even formula for every row. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates

/-- Every admissible shift pair contributes its two orders on a row where
neither of the two component sets has a self-representation. -/
theorem sumRep_off_self_of_complements (U V D E : Set ℕ) (n : ℕ)
    (cover : ∀ k, k ∈ pairSums U V) (hUV : pairSumDirect U V)
    (hUD : pairSumDirect U D) (hVE : pairSumDirect V E)
    (hB : sumRep (pairSums U D) n = 0) (hC : sumRep (pairSums V E) n = 0) :
    sumRep (pairSums U D ∪ pairSums V E) n =
      2 * (((range (n+1)).product (range (n+1))).filter fun p =>
        p.1 ∈ D ∧ p.2 ∈ E ∧ p.1+p.2 ≤ n).card := by
  rw [sumRep_union_of_no_self_pairs _ _ n hB hC]
  unfold mixed
  rw [mixed_card_of_complements U V D E n cover hUV hUD hVE]

/-- On the lower half of the row the only possible pair is its diagonal. -/
private theorem lower_half_count (A : Set ℕ) (n : ℕ) :
    sumRep (A ∩ Set.Iio (n/2+1)) n = if n = 2*(n/2) ∧ n/2 ∈ A then 1 else 0 := by
  classical
  let a := n/2
  let old := A ∩ Set.Iio (a+1)
  let rows := (Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.1 ∈ old ∧ p.2 ∈ old
  have hcard : sumRep old n = rows.card := by
    rw [sumRep_def]
    apply congrArg Finset.card
    ext p
    simp only [rows, Finset.mem_filter]
  have hmem (x y : ℕ) : (x,y) ∈ rows ↔ x+y=n ∧ x ∈ old ∧ y ∈ old := by
    simp only [rows, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  have hshape (x y : ℕ) : (x,y) ∈ rows ↔ x=a ∧ y=a ∧ (n=2*a ∧ a∈A) := by
    rw [hmem]
    constructor
    · rintro ⟨hs,hx,hy⟩
      have h₁ : x < a+1 := hx.2
      have h₂ : y < a+1 := hy.2
      have ha : 2*a ≤ n := by dsimp [a]; omega
      have ex : x=a := by omega
      exact ⟨ex, by omega, by omega, ex ▸ hx.1⟩
    · rintro ⟨hx,hy,hn,ha⟩
      subst x
      subst y
      exact ⟨by omega, ⟨ha,Nat.lt_succ_self _⟩, ⟨ha,Nat.lt_succ_self _⟩⟩
  change sumRep old n = if n=2*a ∧ a∈A then 1 else 0
  rw [hcard]
  by_cases h : n=2*a ∧ a∈A
  · have hr : rows = {(a,a)} := by
      ext ⟨x,y⟩
      rw [hshape, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun hp => ⟨hp.1,hp.2.1⟩, fun hp => ⟨hp.1,hp.2,h⟩⟩
    rw [hr, Finset.card_singleton, if_pos h]
  · have hr : rows = ∅ := by
      ext ⟨x,y⟩
      rw [hshape]
      constructor
      · intro hp
        exact (h hp.2.2).elim
      · intro hp
        exact (Finset.notMem_empty _ hp).elim
    rw [hr, Finset.card_empty, if_neg h]

/-- The parity of an ordered row exactly records its unique possible diagonal. -/
theorem sumRep_mod_two (A : Set ℕ) (n : ℕ) :
    sumRep A n % 2 = if n = 2*(n/2) ∧ n/2 ∈ A then 1 else 0 := by
  have hs := sumRep_dyadic_split A (n/2+1) n (by omega)
  rw [lower_half_count] at hs
  rw [hs]
  split <;> omega

theorem sumRep_double_mod_two (A : Set ℕ) (a : ℕ) :
    sumRep A (2*a) % 2 = if a ∈ A then 1 else 0 := by
  rw [sumRep_mod_two, show 2*a/2=a by omega]
  by_cases ha : a ∈ A <;> simp [ha]

theorem sumRep_double_add_one_mod_two (A : Set ℕ) (a : ℕ) :
    sumRep A (2*a+1) % 2 = 0 := by
  rw [sumRep_mod_two, if_neg (by rintro ⟨h,_⟩; omega)]

/-- Every selected summand forces an exceptional row for any even-valued target. -/
theorem double_mem_forces_exception (A : Set ℕ) (a v : ℕ) (ha : a ∈ A) :
    sumRep A (2*a) ≠ 2*v := by
  have h := sumRep_double_mod_two A a
  rw [if_pos ha] at h
  omega

/-- Through row `2*N` the number of failures of any even target is at least
the number of selected summands through `N`. -/
theorem card_le_even_formula_exceptions (A : Set ℕ) (f : ℕ → ℕ) (N : ℕ) :
    ((range (N+1)).filter fun a => a ∈ A).card ≤
      ((range (2*N+1)).filter fun n => sumRep A n ≠ 2*f n).card := by
  classical
  let X := (range (N+1)).filter fun a => a ∈ A
  let Y := (range (2*N+1)).filter fun n => sumRep A n ≠ 2*f n
  have hsub : X.image (fun a => 2*a) ⊆ Y := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hN,hA⟩ := Finset.mem_filter.mp ha
    have haN := Finset.mem_range.mp hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      double_mem_forces_exception A a (f (2*a)) hA⟩
  have hinj : Function.Injective (fun a : ℕ => 2*a) := by
    intro a b h
    change 2*a = 2*b at h
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact hc

end Erdos66Certificates

#print axioms Erdos66Certificates.sumRep_off_self_of_complements
#print axioms Erdos66Certificates.sumRep_mod_two
#print axioms Erdos66Certificates.sumRep_double_mod_two
#print axioms Erdos66Certificates.sumRep_double_add_one_mod_two
#print axioms Erdos66Certificates.double_mem_forces_exception
#print axioms Erdos66Certificates.card_le_even_formula_exceptions
