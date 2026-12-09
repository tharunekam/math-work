import PrunedPrefixLists
import FlexiblePrefixCompletion

namespace WilsonCRT
open Finset

/-- Exact prefix checks may use a separate catalog bound for each prefix size. -/
theorem no_count_of_exact_prefix_catalogs {k lo U : ℕ} (B : ℕ → ℕ)
    (window : ∀s≤(primesThrough lo).card,U≤B s) (two : 2≤lo)
    (xs : List ℕ) (xsset : xs.toFinset=(primesThrough lo).erase 2)
    (xssorted : xs.Pairwise (·≤·))
    (hi : ℕ → ℕ) (hihi : ∀s≤(primesThrough lo).card,lo≤hi s)
    (cardHi : ∀s≤(primesThrough lo).card,
      (primesThrough (hi s)\primesThrough lo).card=k-s)
    (classes :
      ∀s : ℕ,1≤s → s≤(primesThrough lo).card →
      ∀ys ∈ smallSubsets (B s*(B s+1)) xs (s-1)
        (2*(∏p∈primesThrough (hi s)\primesThrough lo,p)),
      ∀m : ℕ,1≤m → m≤U →
        2*ys.prod*(∏p∈primesThrough (hi s)\primesThrough lo,p)≤m*(m+1) →
        (∀p∈2::ys,p∣m*(m+1)) →
        (m*(m+1)).primeFactors∩primesThrough lo=(2::ys).toFinset →
        (m*(m+1)).primeFactors.card<k)
    {m : ℕ} (pos : 1≤m) (small : m≤U) : (m*(m+1)).primeFactors.card<k := by
  classical
  by_contra! many
  let N := m*(m+1)
  let F := primesThrough lo
  let S := N.primeFactors∩F
  let s := S.card
  have positive : 0<N := by dsimp [N]; positivity
  have prime2 : (2:ℕ).Prime := Nat.prime_two
  have dvd2 : 2∣N := by
    change 2∣m*(m+1)
    have split : m%2=0 ∨ (m+1)%2=0 := by omega
    rcases split with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
  have inF : 2∈F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime2⟩
  have inS : 2∈S := Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime2,dvd2,positive.ne'⟩,inF⟩
  have spos : 1≤s := Finset.card_pos.mpr ⟨2,inS⟩
  have ssmall : s≤F.card := Finset.card_le_card Finset.inter_subset_right
  have floor := prime_intersection_completion_all positive many (hihi s ssmall) (cardHi s ssmall)
  change (∏p∈S,p)*(∏p∈primesThrough (hi s)\F,p)≤N at floor
  let ys := (S.erase 2).sort (·≤·)
  have len : ys.length=s-1 := by
    rw [Finset.length_sort,Finset.card_erase_of_mem inS]
  have prod : 2*ys.prod=∏p∈S,p := by
    have h : ys.prod=∏p∈S.erase 2,p := by
      simpa [ys] using (List.prod_toFinset id ((S.erase 2).sort_nodup (·≤·))).symm
    rw [h]
    nth_rw 2 [←Finset.insert_erase inS]
    rw [Finset.prod_insert (Finset.notMem_erase 2 S)]
  have subset : ys⊆xs := by
    intro p hp
    have pin := Finset.mem_sort.mp hp
    have pF : p∈F.erase 2 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp pin).1,(Finset.mem_inter.mp (Finset.mem_of_mem_erase pin)).2⟩
    exact List.mem_toFinset.mp (by simpa only [xsset] using pF)
  have sub : ys.Sublist xs :=
    List.sublist_of_subperm_of_pairwise (((S.erase 2).sort_nodup _).subperm subset)
      ((S.erase 2).pairwise_sort _) xssorted
  have mass : (2*(∏p∈primesThrough (hi s)\F,p))*ys.prod≤B s*(B s+1) := by
    have equal : (2*(∏p∈primesThrough (hi s)\F,p))*ys.prod =
        (2*ys.prod)*(∏p∈primesThrough (hi s)\F,p) := by ring
    rw [equal,prod]
    exact floor.trans (Nat.mul_le_mul (small.trans (window s ssmall)) (Nat.succ_le_succ (small.trans (window s ssmall))))
  have included := smallSubsets_complete (B s*(B s+1)) sub xssorted
    (2*(∏p∈primesThrough (hi s)\F,p)) mass
  rw [len] at included
  have root (p : ℕ) (hp : p∈2::ys) : p∣m*(m+1) := by
    rcases List.mem_cons.mp hp with rfl | hl
    · exact dvd2
    · exact (Nat.mem_primeFactors.mp
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_sort.mp hl))).1).2.1
  have exactPrefix : (m*(m+1)).primeFactors∩primesThrough lo=(2::ys).toFinset := by
    change S=(2::ys).toFinset
    have sorted : ys.toFinset=S.erase 2 := by
      ext p
      simp [ys]
    rw [List.toFinset_cons,sorted,Finset.insert_erase inS]
  have result := classes s spos ssmall ys included m pos small (by rwa [prod]) root exactPrefix
  omega

/-- The finite interval may shrink while retaining a larger prime-prefix catalog. -/
theorem no_count_of_prefix_classes_window {k lo U B : ℕ} (window : U≤B) (two : 2≤lo)
    (xs : List ℕ) (xsset : xs.toFinset=(primesThrough lo).erase 2)
    (xssorted : xs.Pairwise (·≤·))
    (hi : ℕ → ℕ) (hihi : ∀s≤(primesThrough lo).card,lo≤hi s)
    (cardHi : ∀s≤(primesThrough lo).card,
      (primesThrough (hi s)\primesThrough lo).card=k-s)
    (classes :
      ∀s : ℕ,1≤s → s≤(primesThrough lo).card →
      ∀ys ∈ smallSubsets (B*(B+1)) xs (s-1)
        (2*(∏p∈primesThrough (hi s)\primesThrough lo,p)),
      ∀m : ℕ,1≤m → m≤U →
        2*ys.prod*(∏p∈primesThrough (hi s)\primesThrough lo,p)≤m*(m+1) →
        (∀p∈2::ys,p∣m*(m+1)) →
        (m*(m+1)).primeFactors.card<k)
    {m : ℕ} (pos : 1≤m) (small : m≤U) : (m*(m+1)).primeFactors.card<k := by
  exact no_count_of_exact_prefix_catalogs (fun _ => B) (fun _ _ => window) two xs xsset
    xssorted hi hihi cardHi
    (fun s hs hc ys hy m hm hU mass root _ => classes s hs hc ys hy m hm hU mass root)
    pos small

/-- A finite family of prime-prefix checks excludes the original count. -/
theorem no_count_of_prefix_classes_general {k lo U : ℕ} (two : 2≤lo)
    (xs : List ℕ) (xsset : xs.toFinset=(primesThrough lo).erase 2)
    (xssorted : xs.Pairwise (·≤·))
    (hi : ℕ → ℕ) (hihi : ∀s≤(primesThrough lo).card,lo≤hi s)
    (cardHi : ∀s≤(primesThrough lo).card,
      (primesThrough (hi s)\primesThrough lo).card=k-s)
    (classes :
      ∀s : ℕ,1≤s → s≤(primesThrough lo).card →
      ∀ys ∈ smallSubsets (U*(U+1)) xs (s-1)
        (2*(∏p∈primesThrough (hi s)\primesThrough lo,p)),
      ∀m : ℕ,1≤m → m≤U →
        2*ys.prod*(∏p∈primesThrough (hi s)\primesThrough lo,p)≤m*(m+1) →
        (∀p∈2::ys,p∣m*(m+1)) →
        (m*(m+1)).primeFactors.card<k)
    {m : ℕ} (pos : 1≤m) (small : m≤U) : (m*(m+1)).primeFactors.card<k := by
  exact no_count_of_prefix_classes_window (U := U) (B := U) le_rfl two xs xsset
    xssorted hi hihi cardHi classes pos small

#print axioms no_count_of_exact_prefix_catalogs
#print axioms no_count_of_prefix_classes_window
#print axioms no_count_of_prefix_classes_general
end WilsonCRT
