import PrimeWindows

namespace WilsonCRT
open Finset

/-- Near a reference primorial, a supporting squarefree divisor is the
whole pronic number. Inserting a missing small prime forces that prime into
the support. Erasing a large prime gives an explicit maximum for its size. -/
theorem support_in_small_primorial_window {k m M lo mid hi f u : ℕ}
    (pos : 1 ≤ m) (small : m ≤ M) (S : Finset ℕ)
    (size : S.card=k) (pr : ∀ p ∈ S,p.Prime) (dvd : (∏ p ∈ S,p) ∣ m*(m+1))
    (below : ((range (lo+1)).filter Nat.Prime).card=k-1)
    (here : ((range (mid+1)).filter Nat.Prime).card=k)
    (above : ((range (hi+1)).filter Nat.Prime).card=k+1)
    (double : M*(M+1) < 2*(∏ p ∈ (range (mid+1)).filter Nat.Prime,p))
    (force : f*(M*(M+1))<∏ p ∈ (range (hi+1)).filter Nat.Prime,p)
    (limit : M*(M+1) < (u+1)*(∏ p ∈ (range (lo+1)).filter Nat.Prime,p)) :
    m*(m+1)=∏ p ∈ S,p ∧ (range (f+1)).filter Nat.Prime ⊆ S ∧
      S ⊆ (range (u+1)).filter Nat.Prime := by
  classical
  let D := ∏ p ∈ S,p
  have hpos : 0 < m*(m+1) := by positivity
  have cap := Nat.mul_le_mul small (Nat.succ_le_succ small)
  have hD : D ≤ M*(M+1) := (Nat.le_of_dvd hpos dvd).trans cap
  have low := prime_prefix_le mid S (here.trans size.symm) pr
  obtain ⟨q,hq⟩ := dvd
  change m*(m+1)=D*q at hq
  have hqpos : 0 < q := by
    by_contra! h
    have hz : q=0 := by omega
    rw [hz,Nat.mul_zero] at hq
    omega
  have value : q=1 := by
    by_contra ne
    have large := Nat.mul_le_mul_left D (show 2 ≤ q by omega)
    change (∏ p ∈ (range (mid+1)).filter Nat.Prime,p) ≤ D at low
    omega
  refine ⟨by simpa only [value,Nat.mul_one,D] using hq,?_,?_⟩
  · intro p hp
    obtain ⟨hr,hpprime⟩ := mem_filter.mp hp
    have psmall : p ≤ f := Nat.le_of_lt_succ (mem_range.mp hr)
    by_contra miss
    have card : ((range (hi+1)).filter Nat.Prime).card = (insert p S).card := by
      rw [Finset.card_insert_of_notMem miss,size,above]
    have prime' (q : ℕ) (hq' : q ∈ insert p S) : q.Prime := by
      rcases mem_insert.mp hq' with rfl | h
      · exact hpprime
      · exact pr q h
    have bound := prime_prefix_le hi (insert p S) card prime'
    rw [Finset.prod_insert miss] at bound
    exact (Nat.not_lt_of_ge (bound.trans (Nat.mul_le_mul psmall hD))) force
  · intro p hp
    refine mem_filter.mpr ⟨mem_range.mpr ?_,pr p hp⟩
    have card : ((range (lo+1)).filter Nat.Prime).card = (S.erase p).card := by
      rw [Finset.card_erase_of_mem hp,size,below]
    have bound := prime_prefix_le lo (S.erase p) card
      (fun q h => pr q (Finset.mem_of_mem_erase h))
    have reconstruct : p*(∏ q ∈ S.erase p,q) = D := by
      change p*(∏ q ∈ S.erase p,q)=∏ q ∈ S,q
      nth_rw 2 [← Finset.insert_erase hp]
      rw [Finset.prod_insert (Finset.notMem_erase p S)]
    by_contra! large
    have tooLarge := Nat.mul_le_mul large bound
    rw [reconstruct] at tooLarge
    exact (Nat.not_lt_of_ge (tooLarge.trans hD)) limit

/-- The residual list is finite and all its candidates are tested by an
integer square root. For a pronic number z=m(m+1), 4z+1=(2m+1)^2. -/
theorem no_count_of_small_support_sieve {k M lo mid hi f u j : ℕ}
    (below : ((range (lo+1)).filter Nat.Prime).card=k-1)
    (here : ((range (mid+1)).filter Nat.Prime).card=k)
    (above : ((range (hi+1)).filter Nat.Prime).card=k+1)
    (remain : k-((range (f+1)).filter Nat.Prime).card=j)
    (double : M*(M+1) < 2*(∏ p ∈ (range (mid+1)).filter Nat.Prime,p))
    (force : f*(M*(M+1))<∏ p ∈ (range (hi+1)).filter Nat.Prime,p)
    (limit : M*(M+1) < (u+1)*(∏ p ∈ (range (lo+1)).filter Nat.Prime,p))
    (checked :
      let F := (range (f+1)).filter Nat.Prime
      let A := (range (u+1)).filter Nat.Prime
      (((A\F).powersetCard j).filter (fun R =>
        let d := (∏ p ∈ R,p)*(∏ p ∈ F,p)
        d ≤ M*(M+1) ∧ (4*d+1).sqrt^2 = 4*d+1)) = ∅)
    {m : ℕ} (pos : 1 ≤ m) (small : m ≤ M) : (m*(m+1)).primeFactors.card < k := by
  classical
  by_contra! overshoot
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq overshoot
  have pr : ∀ p ∈ S,p.Prime := fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1
  have hdiv := (Finset.prod_dvd_prod_of_subset S _ id sub).trans (m*(m+1)).prod_primeFactors_dvd
  obtain ⟨value,inc,within⟩ := support_in_small_primorial_window pos small S size pr hdiv
    below here above double force limit
  let F := (range (f+1)).filter Nat.Prime
  let A := (range (u+1)).filter Nat.Prime
  have supp : S\F ∈ (A\F).powersetCard j := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨within hs,hf⟩
    · rw [Finset.card_sdiff_of_subset inc,size]
      exact remain
  have product : (∏ p ∈ S\F,p)*(∏ p ∈ F,p)=m*(m+1) :=
    (Finset.prod_sdiff (f:=id) inc).trans value.symm
  have square : (4*(m*(m+1))+1).sqrt^2 = 4*(m*(m+1))+1 := by
    rw [show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq']
  have selected : S\F ∈ ((A\F).powersetCard j).filter (fun R =>
      let d := (∏ p ∈ R,p)*(∏ p ∈ F,p)
      d ≤ M*(M+1) ∧ (4*d+1).sqrt^2=4*d+1) := by
    apply Finset.mem_filter.mpr
    refine ⟨supp,?_,?_⟩
    · simpa only [product] using Nat.mul_le_mul small (Nat.succ_le_succ small)
    · simpa only [product] using square
  change ((A\F).powersetCard j).filter _ = ∅ at checked
  rw [checked] at selected
  exact Finset.notMem_empty (S\F) selected

theorem no_25_through_residual_window {m : ℕ} (pos : 1 ≤ m)
    (small : m ≤ 1800000000000000000) : (m*(m+1)).primeFactors.card < 25 :=
  no_count_of_small_support_sieve (lo:=89) (mid:=97) (hi:=101)
    (f:=71) (u:=136) (j:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms no_25_through_residual_window

theorem no_26_through_residual_window {m : ℕ} (pos : 1 ≤ m)
    (small : m ≤ 18000000000000000000) : (m*(m+1)).primeFactors.card < 26 :=
  no_count_of_small_support_sieve (lo:=97) (mid:=101) (hi:=103)
    (f:=73) (u:=140) (j:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms no_26_through_residual_window

theorem no_27_through_residual_window {m : ℕ} (pos : 1 ≤ m)
    (small : m ≤ 180000000000000000000) : (m*(m+1)).primeFactors.card < 27 :=
  no_count_of_small_support_sieve (lo:=101) (mid:=103) (hi:=107)
    (f:=79) (u:=139) (j:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms no_27_through_residual_window

end WilsonCRT
