prelude
import WitegGenuineDispatch
import WitegBalanceLower
import CoveredBranch

namespace WitegRealized5849
open WitegForest WitegBalance WitegGenuineDispatch WitegPrimePoolCover WitegCoveredBranch
open WitegChildState

abbrev Realized (c : Config) (z m d : Nat) (cost : Nat → Nat) (s : State) :=
  ∃ pending, Live c z m d cost s pending

private theorem early_of_permitted {w p : Nat} (h : WitegDonorFilter.permitted w p = true) :
    early w p = true := (Bool.and_eq_true_iff.mp h).1

/-- The filter change preserves the particular genuine pair. No equality of
the two candidate lists is required. -/
private theorem weaken {w L p d : Nat} {tags : List Nat} (ok : early w p = true)
    (mem : (p,d) ∈ WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w)) :
    (p,d) ∈ WitegFiniteAbundance.slabCandidates L w tags (early w) := by
  obtain ⟨tag,ht,inner⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,hi,selected⟩ := List.mem_filterMap.mp inner
  apply List.mem_flatMap.mpr
  refine ⟨tag,ht,List.mem_filterMap.mpr ⟨i,hi,?_⟩⟩
  dsimp only at selected ⊢
  split at selected
  · rename_i geom
    cases selected
    rw [if_pos ⟨geom.1,geom.2.1,geom.2.2.1,ok⟩]
  · cases selected

private theorem next_eq (L : Nat) (s : State) (chosen : List Pair)
    (one : (kept s.tags chosen).1=1) :
    next L s chosen = some (⟨2*L,nextTags s.tags chosen,
      s.ratio.mul (Fraction.product ((chosen.map Prod.fst).map factor))⟩ : State) := by
  change (match kept s.tags chosen with
    | (rem,ks) => if rem != 1 then none else
      some (⟨2*L,(chosen.map Prod.fst ++ ks).mergeSort,
        s.ratio.mul (Fraction.product ((chosen.map Prod.fst).map factor))⟩ : State)) = _
  cases he : kept s.tags chosen with
  | mk rem ks =>
    have hr : rem=1 := by simpa only [he] using one
    subst rem
    simp only [nextTags,he]
    rfl

/-- A genuine state has a surviving child for the certified table's wider
prime-covering pool. The selected pairs may be listed in a different order
than the literal Fermat-filtered dispatcher. -/
theorem covered_step {c : Config} {z m d : Nat} {cost : Nat → Nat}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d < m)
    (s : State) (es : List Entry) (guard : lowerAt s < 2^53)
    (cert : checked 5849 (lowerAt s) s.tags es = true) (state : Realized c z m d cost s) :
    ∃ t, some t ∈ coveredChildren (lowerAt s) s es ∧ Realized c z m d cost t := by
  obtain ⟨pending,real⟩ := state
  let L := lowerAt s
  have old : s.lower ≤ L := Nat.le_max_left ..
  have large : 3<L := Nat.lt_of_lt_of_le real.large old
  have even : L%2=0 := WitegBalanceJump.even_cutoff (by have := real.large; omega) real.even
  have bound : L < 2^53 := guard
  have range : ∀ p ∈ pending, L ≤ p := WitegBalanceJump.covers real.balance strict
    (by decide) (fun p hp => (real.ground p hp).1)
  have admiss := WitegCoveredSlab.candidates cost even large (by omega : 2 ≤ c.w)
    largeZ (Or.inl bound) real.resources real.ledger (fun p hp => ⟨range p hp,(real.ground p hp).2⟩)
  have coverage (p : Nat) (hp : p ∈ pending) (hi : p < 2*L) : (p,cost p) ∈ survivors es := by
    have found := weaken (early_of_permitted (real.ground p hp).2.1) (admiss p hp hi)
    rw [base] at found
    exact covers cert found (real.resources p (List.mem_append_right _ hp)).2
  obtain ⟨chosen,mem,perm,one,ledger,order,pool,resources,sorted,futureMember,bal⟩ :=
    WitegSlabPartition.advance cost even real.balance real.pool real.sorted real.resources real.ledger
      (fun p hp => by
        obtain ⟨_,_,k,i,j,hk,odd,form⟩ := real.ground p hp
        exact ⟨range p hp,k,c.w^i*z^j,hk,by simpa only [Nat.mul_assoc] using odd,
          by simpa only [Nat.mul_assoc] using form⟩) coverage
  let t : State := ⟨2*L,nextTags s.tags chosen,s.ratio.mul
    (Fraction.product ((chosen.map Prod.fst).map factor))⟩
  refine ⟨t,?_,WitegSlabPartition.future L pending,?_⟩
  · have entered := child_mem (L:=L) (s:=s) mem
    rw [next_eq L s chosen one] at entered
    exact entered
  · refine ⟨by change 3 < 2*L; omega,by change (2*L)%2=0; omega,bal,pool,sorted,resources,?_,ledger,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with tag|later
      · exact next_sizes (fun p hp => real.sizes p (List.mem_append_left _ hp))
          (fun p hp => real.sizes p (List.mem_append_right _ (selected_parent perm hp)))
          (fun p hp => (real.resources p (List.mem_append_left _ hp)).2)
          (of_decide_eq_true (List.mem_filter.mp mem).2) q tag
      · exact real.sizes q (List.mem_append_right _ (futureMember q later).1)
    · intro p hp
      obtain ⟨oldMem,lo⟩ := futureMember p hp
      exact ⟨lo,(real.ground p oldMem).2⟩


#print axioms covered_step
end WitegRealized5849
