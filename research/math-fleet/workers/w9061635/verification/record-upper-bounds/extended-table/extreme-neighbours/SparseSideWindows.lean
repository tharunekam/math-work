import PrimeWindows

namespace WilsonCRT
open Finset

theorem support_in_bounded_number {k z H lo mid hi f u : ℕ}
    (hpos : 0 < z) (cap : z ≤ H) (S : Finset ℕ)
    (size : S.card=k) (pr : ∀ p ∈ S,p.Prime) (dvd : (∏ p ∈ S,p) ∣ z)
    (below : ((range (lo+1)).filter Nat.Prime).card=k-1)
    (here : ((range (mid+1)).filter Nat.Prime).card=k)
    (above : ((range (hi+1)).filter Nat.Prime).card=k+1)
    (double : H < 2*(∏ p ∈ (range (mid+1)).filter Nat.Prime,p))
    (force : f*(H)<∏ p ∈ (range (hi+1)).filter Nat.Prime,p)
    (limit : H < (u+1)*(∏ p ∈ (range (lo+1)).filter Nat.Prime,p)) :
    z=∏ p ∈ S,p ∧ (range (f+1)).filter Nat.Prime ⊆ S ∧
      S ⊆ (range (u+1)).filter Nat.Prime := by
  classical
  let D := ∏ p ∈ S,p
  have hD : D ≤ H := (Nat.le_of_dvd hpos dvd).trans cap
  have low := prime_prefix_le mid S (here.trans size.symm) pr
  obtain ⟨q,hq⟩ := dvd
  change z=D*q at hq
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


/-- Enumerate all integers with the required prime support in a window
whose upper endpoint is less than twice the reference primorial. -/
theorem member_of_sparse_prime_window {k z H lo mid hi f u j : ℕ} (X : Finset ℕ)
    (below : ((range (lo+1)).filter Nat.Prime).card=k-1)
    (here : ((range (mid+1)).filter Nat.Prime).card=k)
    (above : ((range (hi+1)).filter Nat.Prime).card=k+1)
    (remain : k-((range (f+1)).filter Nat.Prime).card=j)
    (double : H < 2*(∏ p ∈ (range (mid+1)).filter Nat.Prime,p))
    (force : f*H<∏ p ∈ (range (hi+1)).filter Nat.Prime,p)
    (limit : H < (u+1)*(∏ p ∈ (range (lo+1)).filter Nat.Prime,p))
    (checked :
      let F := (range (f+1)).filter Nat.Prime
      let A := (range (u+1)).filter Nat.Prime
      ∀ R ∈ (A\F).powersetCard j,
        let d := (∏ p ∈ R,p)*(∏ p ∈ F,p)
        d ≤ H → d ∈ X)
    (pos : 0 < z) (small : z ≤ H) (overshoot : k ≤ z.primeFactors.card) : z ∈ X := by
  classical
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq overshoot
  have pr : ∀ p ∈ S,p.Prime := fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1
  have div := (Finset.prod_dvd_prod_of_subset S _ id sub).trans z.prod_primeFactors_dvd
  obtain ⟨value,inc,within⟩ := support_in_bounded_number pos small S size pr div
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
  have product : (∏ p ∈ S\F,p)*(∏ p ∈ F,p)=z :=
    (Finset.prod_sdiff (f:=id) inc).trans value.symm
  have under : (∏ p ∈ S\F,p)*(∏ p ∈ F,p) ≤ H := by simpa only [product] using small
  simpa only [product] using checked (S\F) supp under

/-- Finite trial division plus an elementary power lower bound controls
the number of distinct primes in an otherwise unfactored cofactor. -/
theorem factor_count_of_cutoff {y A R k t : ℕ} (eq : y=A*R) (apos : 0 < A) (rpos : 0 < R)
    (none : ((range (t+1)).filter (fun p => p.Prime ∧ p ∣ R))=∅)
    (small : R < (t+1)^(k-A.primeFactors.card)) : y.primeFactors.card < k := by
  have low (p : ℕ) (hp : p ∈ R.primeFactors) : t+1 ≤ p := by
    by_contra! short
    have mem : p ∈ (range (t+1)).filter (fun q => q.Prime ∧ q ∣ R) :=
      mem_filter.mpr ⟨mem_range.mpr short,(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
    rw [none] at mem
    exact Finset.notMem_empty p mem
  have residual : R.primeFactors.card < k-A.primeFactors.card := by
    by_contra! many
    obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq many
    have bound := Finset.pow_card_le_prod S id (t+1) (fun p hp => low p (sub hp))
    rw [sz] at bound
    have div := (Finset.prod_dvd_prod_of_subset S _ id sub).trans R.prod_primeFactors_dvd
    exact (Nat.not_lt_of_ge (bound.trans (Nat.le_of_dvd rpos div))) small
  rw [eq,Nat.primeFactors_mul apos.ne' rpos.ne']
  have union := Finset.card_union_le A.primeFactors R.primeFactors
  omega

#print axioms member_of_sparse_prime_window
#print axioms factor_count_of_cutoff
end WilsonCRT
