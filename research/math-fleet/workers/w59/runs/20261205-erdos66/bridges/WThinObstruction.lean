import TernaryTail

/-! A finite self-sum support bound excludes large low-representation subsets
of either constituent of the base-four construction. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

/-- A cap on the ambient representation count bounds the square of a finite
subset's size by the number of available sum rows times the cap. -/
theorem square_le_rows_mul_cap (F T : Finset ℕ) (A : Set ℕ) (K : ℕ)
    (hA : ∀ a ∈ F, a ∈ A) (hT : ∀ a ∈ F, ∀ b ∈ F, a+b ∈ T)
    (hcap : ∀ n ∈ T, sumRep A n ≤ K) : F.card^2 ≤ T.card*K := by
  classical
  let row (p : ℕ × ℕ) := p.1+p.2
  have hf (n : ℕ) :
      (((F.product F).filter fun p => row p=n).card) ≤ sumRep A n := by
    rw [sumRep_def]
    apply Finset.card_le_card
    rintro ⟨a,b⟩ hp
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr he,hA a ha,hA b hb⟩
  calc
    _ = (F.product F).card := by rw [explicit_product_card,pow_two]
    _ = ∑ n ∈ T, ((F.product F).filter fun p => row p=n).card := by
      apply Finset.card_eq_sum_card_fiberwise
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      exact hT a ha b hb
    _ ≤ ∑ _n ∈ T, K := Finset.sum_le_sum fun n hn => (hf n).trans (hcap n hn)
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform finite obstruction under arbitrary deletion or replacement.
At every scale, each constituent's retained population obeys this inequality. -/
theorem thin_constituent_cap (F : Finset ℕ) (A : Set ℕ) (m K : ℕ)
    (hA : ∀ a ∈ F, a ∈ A ∧ a < 4^m)
    (hpart : (∀ a ∈ F, a ∈ U) ∨ (∀ a ∈ F, a ∈ pairSums V shifts))
    (hcap : ∀ n < 2*4^m, sumRep A n ≤ K) :
    F.card^2 ≤ (3^(m+1)*(1+(m+1)*(m+1)))*K := by
  classical
  let T := (exceptionalCover (m+1)).filter fun n => n < 2*4^m
  have hT (a : ℕ) (ha : a ∈ F) (b : ℕ) (hb : b ∈ F) : a+b ∈ T := by
    have h₁ := (hA a ha).2
    have h₂ := (hA b hb).2
    have hlt : a+b < 4^(m+1) := by rw [pow_succ]; omega
    apply Finset.mem_filter.mpr
    refine ⟨?_,by omega⟩
    rcases hpart with h | h
    · exact Finset.mem_union_left _ (sum_word (m+1) (h a ha) (h b hb) hlt)
    · obtain ⟨_,⟨u,hu,rfl⟩,_,⟨i,rfl⟩,he⟩ := h a ha
      obtain ⟨_,⟨v,hv,rfl⟩,_,⟨j,rfl⟩,hf⟩ := h b hb
      change 2*u+4^i=a at he
      change 2*v+4^j=b at hf
      exact shifted_sum_in_cover (m+1) u v i j hlt hu hv (by omega)
  have h := square_le_rows_mul_cap F T A K (fun a ha => (hA a ha).1) hT
    (fun n hn => hcap n (Finset.mem_filter.mp hn).2)
  exact h.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (cover_card (m+1))))

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.square_le_rows_mul_cap
#print axioms Erdos66Certificates.BaseFour.thin_constituent_cap
