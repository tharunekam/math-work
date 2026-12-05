import W34FiveTransportAlgebra

/-!
# Pure three-sum multiplicity and repeated-label transport errors
-/

open scoped BigOperators

namespace W34FiveTransportCounts

open W34GroupSigned W34FiveTransportAlgebra

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def partners (A : Finset G) (x : G) : Finset G :=
  A.filter (fun b => x-b ∈ A)

def firstLabels (A : Finset G) (x : G) : Finset G :=
  A.filter (fun a => (partners A (x-a)).Nonempty)

theorem partners_card_le_two {A : Finset G} (hB3 : IsB3 A) (x : G) :
    (partners A x).card ≤ 2 := by
  by_cases h : (partners A x).Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨hdA,heA⟩ := Finset.mem_filter.mp hd
    apply (Finset.card_le_card (t := {d,x-d}) ?_).trans Finset.card_le_two
    intro a ha
    obtain ⟨haA,hbA⟩ := Finset.mem_filter.mp ha
    obtain heq | heq := pair_sum_unique hB3 haA hbA hdA heA
      (show a+(x-a) = d+(x-d) by abel)
    · exact Finset.mem_insert.mpr (Or.inl heq.1)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq.1))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem firstLabels_card_le_three {A : Finset G} (hB3 : IsB3 A) (x : G) :
    (firstLabels A x).card ≤ 3 := by
  by_cases h : (firstLabels A x).Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨hdA,e,he⟩ := Finset.mem_filter.mp hd
    obtain ⟨heA,hfA⟩ := Finset.mem_filter.mp he
    let f := x-d-e
    have hf : f ∈ A := hfA
    have hsub : firstLabels A x ⊆ {d,e,f} := by
      intro a ha
      obtain ⟨haA,b,hb⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA,hcA⟩ := Finset.mem_filter.mp hb
      let c := x-a-b
      have hc : c ∈ A := hcA
      have hm : (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset G)) =
          (d ::ₘ e ::ₘ f ::ₘ (0 : Multiset G)) := by
        apply hB3
        · simp
        · simp
        · intro z hz
          simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · intro z hz
          simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero,c,f]
          abel
      have hmem : a ∈ d ::ₘ e ::ₘ f ::ₘ (0 : Multiset G) := by rw [← hm]; simp
      simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false,
        Finset.mem_insert,Finset.mem_singleton] using hmem
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem down_twice (A : Finset G) (x : G) :
    down A (down A spike) x = ((partners A x).card : ℤ) := by
  rw [down_spike]
  change (∑ b ∈ A, indicator A (x + -b)) = _
  simp only [indicator,← sub_eq_add_neg,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,partners]

theorem pure_le_six {A : Finset G} (hB3 : IsB3 A) (x : G) : pure A x ≤ 6 := by
  have heq : pure A x = ∑ a ∈ firstLabels A x, ((partners A (x-a)).card : ℤ) := by
    change (∑ a ∈ A, down A (down A spike) (x + -a)) = _
    simp only [down_twice,← sub_eq_add_neg]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    have hno : ¬(partners A (x-a)).Nonempty := fun hp => hn (Finset.mem_filter.mpr ⟨ha,hp⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hno]
    simp
  rw [heq]
  calc
    _ ≤ ∑ _a ∈ firstLabels A x, (2:ℤ) := by
      apply Finset.sum_le_sum
      intro a _
      exact_mod_cast partners_card_le_two hB3 (x-a)
    _ = ((firstLabels A x).card : ℤ)*2 := by simp
    _ ≤ 6 := by
      have h := firstLabels_card_le_three hB3 x
      omega

theorem sum_doubled_exception {A : Finset G} (hB3 : IsB3 A) (x : G) :
    (∑ u ∈ A, indicator A (u+u-x)) ≤ 1 := by
  let S := A.filter (fun u => u+u-x ∈ A)
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨huA,hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA,hv'⟩ := Finset.mem_filter.mp hv
    have heq : (u,u+u-x) = (v,v+v-x) := by
      apply doubled_sub_injOn hB3 (Finset.mem_product.mpr ⟨huA,hu'⟩)
        (Finset.mem_product.mpr ⟨hvA,hv'⟩)
      dsimp only
      abel
    exact congrArg Prod.fst heq
  have he : (∑ u ∈ A, indicator A (u+u-x)) = (S.card : ℤ) := by
    simp only [indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,S]
  rw [he]
  exact_mod_cast hs

theorem signed_upper {A : Finset G} (hB3 : IsB3 A) (y : G) :
    signed A y ≤ 2+2*(A.card : ℤ)*indicator A y := by
  rw [signed_eq_fiber,signed_fiber_indicator_identity hB3]
  by_cases hs : y ∈ signedSupport A <;> by_cases hj : y ∈ doubledImage A <;>
    by_cases ha : y ∈ A <;> simp [indicator,hs,hj,ha] <;> omega

theorem diffAverage_doubled_le {A : Finset G} (hB3 : IsB3 A) (x : G) :
    diffAverage A (indicator (doubledImage A)) x ≤ 4*(A.card : ℤ) := by
  rw [diffAverage_doubled A hB3]
  change (∑ u ∈ A, signed A (-(x + -(u+u)))) ≤ _
  have he (u : G) : -(x + -(u+u)) = u+u-x := by abel
  simp only [he]
  calc
    _ ≤ ∑ u ∈ A, (2+2*(A.card : ℤ)*indicator A (u+u-x)) :=
      Finset.sum_le_sum (fun u _ => signed_upper hB3 _)
    _ = (A.card : ℤ)*2+(2*(A.card : ℤ))*(∑ u ∈ A, indicator A (u+u-x)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (sum_doubled_exception hB3 x)
        (show 0 ≤ 2*(A.card : ℤ) by positivity)
      linarith

theorem sumAverage_doubled_le {A : Finset G} (hB3 : IsB3 A) (x : G) :
    sumAverage A (indicator (doubledImage A)) x ≤ 6*(A.card : ℤ) := by
  rw [sumAverage_doubled A hB3]
  change (∑ u ∈ A, pure A (x+(u+u))) ≤ _
  calc
    _ ≤ ∑ _u ∈ A, (6:ℤ) := Finset.sum_le_sum (fun u _ => pure_le_six hB3 _)
    _ = _ := by simp [mul_comm]

end W34FiveTransportCounts
