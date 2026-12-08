prelude
import WitegForest
import WitegCoveredSlab
import WitegBalanceJump

namespace WitegGenuineDispatch
open WitegForest WitegBalance WitegChildState WitegTreeTraversal

/-- All state-dependent hypotheses of a feasible search node. The repeated
multiplier m/d and genuine cost function remain fixed throughout the tree. -/
structure Live (c : Config) (z m d : Nat) (cost : Nat → Nat) (s : State) (pending : List Nat) : Prop where
  large : 3 < s.lower
  even : s.lower%2=0
  balance : Balanced s.ratio pending m d target.num target.den
  pool : (s.tags ++ pending).Nodup
  sorted : pending.Pairwise (· < ·)
  resources : ∀ q ∈ s.tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q
  sizes : ∀ q ∈ s.tags ++ pending, 2 ≤ q
  ledger : (pending.map cost).prod ∣ s.tags.prod*pending.prod
  ground : ∀ p ∈ pending, s.lower ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
    ∃ k i j, 0 < k ∧ (c.w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(c.w^i*(z^j*cost p))

abbrev lowerAt (s : State) :=
  WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)

private def child (s : State) (L : Nat) (chosen : List Pair) : State :=
  ⟨2*L,nextTags s.tags chosen,s.ratio.mul (Fraction.product ((chosen.map Prod.fst).map factor))⟩

private def entry (s : State) (L : Nat) (chosen : List Pair) : Option State :=
  let (rem, keep) := kept s.tags chosen
  let ps := chosen.map Prod.fst
  if rem != 1 then none else
    some ⟨2*L,(ps ++ keep).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩

private theorem successful {s : State} {L : Nat} {chosen : List Pair}
    (one : (kept s.tags chosen).1 = 1) : entry s L chosen = some (child s L chosen) := by
  cases he : kept s.tags chosen with
  | mk rem keep =>
    have hr : rem = 1 := by simpa only [he] using one
    subst rem
    simp only [entry,child,nextTags,he]
    rfl

private theorem expansion {c : Config} {s : State} {cs : List (Option State)}
    (branch : dispatch c s = .children cs) :
    (¬ (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)) ∧
    cs = ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s))) := by
  change (if !s.ratio.lt target then .lower else
    if (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target then .upper else
    if (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z) then .cutoff else
    .children ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s)))) =
      WitegTreeTraversal.Decision.children cs at branch
  split at branch
  · cases branch
  · split at branch
    · cases branch
    · by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
      · rw [if_pos hit] at branch
        cases branch
      · rw [if_neg hit] at branch
        exact ⟨hit,(WitegTreeTraversal.Decision.children.inj branch).symm⟩

/-- Every sorted child tag inherits the lower bound of its original pool,
whether it was newly processed or kept by the exact quotient. -/
theorem next_sizes {tags : List Nat} {chosen : List Pair}
    (old : ∀ p ∈ tags, 2 ≤ p) (fresh : ∀ p ∈ chosen.map Prod.fst, 2 ≤ p)
    (prime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (paid : (chosen.map Prod.snd).prod ∣ tags.prod) :
    ∀ q ∈ nextTags tags chosen, 2 ≤ q := by
  have quotient : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm,Nat.mul_div_cancel' paid]⟩
  have keptSub := (WitegTagConsume.consume_exact
    (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (old q hq)) prime quotient).2.2
  intro q hq
  rw [nextTags,List.mem_mergeSort,List.mem_append] at hq
  rcases hq with processed | keptMem
  · exact fresh q processed
  · exact old q (keptSub.subset (by simpa using keptMem))

/-- Genuine selected donors belonged to the original pending list. -/
theorem selected_parent {chosen : List Pair} {L : Nat} {cost : Nat → Nat} {pending : List Nat}
    (h : chosen.Perm (WitegSlabPartition.pairs cost L pending)) {p : Nat}
    (mem : p ∈ chosen.map Prod.fst) : p ∈ pending := by
  have hq := (h.map Prod.fst).mem_iff.mp mem
  simp only [WitegSlabPartition.pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq] at hq
  exact (List.mem_filter.mp hq).1

/-- Every expansion of a feasible state in the actual dispatcher has a
successful child containing exactly the donors past the jumped dyadic slab.
Consequently the existential feasibility predicate can be used directly in
the finite tree traversal induction. -/
theorem child_exists {c : Config} {z m d : Nat} {cost : Nat → Nat} {s : State}
    {pending : List Nat} {cs : List (Option State)}
    (live : Live c z m d cost s pending) (strict : d < m) (hw : 2 ≤ c.w)
    (zlo : c.Z ≤ z) (residue : c.residue = true → z%3=2)
    (expanded : dispatch c s = .children cs) :
    ∃ t, some t ∈ cs ∧ t.lower = 2*lowerAt s ∧ t.tags.Pairwise (· ≤ ·) ∧
      Live c z m d cost t (WitegSlabPartition.future (lowerAt s) pending) := by
  let L := lowerAt s
  have old : s.lower ≤ L := Nat.le_max_left .. 
  have newLarge : 3 < L := Nat.lt_of_lt_of_le live.large old
  have newEven : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have lower : ∀ p ∈ pending, L ≤ p := WitegBalanceJump.covers live.balance strict
    (by decide) (fun p hp => (live.ground p hp).1)
  obtain ⟨before,list⟩ := expansion expanded
  have cut : L<c.Z ∨ (z%3=2 ∧ 2*L ≤ 4*c.Z-1) := by
    cases mode : c.residue with
    | false => exact Or.inl (by simpa only [mode,Bool.false_eq_true,↓reduceIte,Nat.not_le] using before)
    | true => exact Or.inr ⟨residue mode, by simpa only [mode,↓reduceIte,Nat.not_lt] using before⟩
  obtain ⟨chosen,mem,perm,one,ledger,order,pool,resources,sorted,futureMember,balance⟩ :=
    WitegCoveredSlab.advance cost newEven newLarge hw zlo cut live.balance live.pool live.sorted
      live.resources live.ledger (fun p hp => ⟨lower p hp,(live.ground p hp).2⟩)
  refine ⟨child s L chosen,?_,rfl,order,?_⟩
  · rw [list]
    exact List.mem_map.mpr ⟨chosen,mem,successful one⟩
  · refine ⟨by change 3 < 2*L; omega, by change (2*L)%2=0; omega, balance,pool,sorted,
      resources,?_,ledger,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with tag | later
      · exact next_sizes (fun p hp => live.sizes p (List.mem_append_left _ hp))
          (fun p hp => live.sizes p (List.mem_append_right _ (selected_parent perm hp)))
          (fun p hp => (live.resources p (List.mem_append_left _ hp)).2)
          (of_decide_eq_true (List.mem_filter.mp mem).2) q tag
      · exact live.sizes q (List.mem_append_right _ (futureMember q later).1)
    · intro p hp
      obtain ⟨parentMem,nextBound⟩ := futureMember p hp
      exact ⟨nextBound,(live.ground p parentMem).2⟩

#print axioms child_exists
end WitegGenuineDispatch
