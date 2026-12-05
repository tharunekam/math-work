module
prelude
public import NearDifferenceCapacity
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.Omega

@[expose] public section
namespace Erdos41.RankGapPacking

/-- The common integer budget for many rank windows. Each starting rank may
choose a different positive or zero window length, including across shells. -/
theorem rank_window_budget (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (f span : Nat → Nat) (old starts : List Nat) (H : Nat)
    (increasing : ∀ i j, i < j → f i < f j) (support : ∀ i, P (f i))
    (oldDistinct : old.Nodup) (startDistinct : starts.Nodup)
    (oldSupport : ∀ x ∈ old, P x ∧ x ≤ H)
    (separate : ∀ x ∈ old, ∀ i ∈ starts, x < f i)
    (short : ∀ i ∈ starts, f (i+span i) ≤ f i+H) :
    old.length*(starts.map span).sum ≤ 2*H+1 := by
  let entry (i d : Nat) := (f i, f (i+(d+1)))
  let block (i : Nat) := (List.range (span i)).map (entry i)
  have inject {i j : Nat} (same : f i=f j) : i=j := by
    rcases (show i=j ∨ i<j ∨ j<i by omega) with eq | lt | gt
    · exact eq
    · have h := increasing _ _ lt
      omega
    · have h := increasing _ _ gt
      omega
  have weak {i j : Nat} (ij : i ≤ j) : f i ≤ f j := by
    rcases (show i=j ∨ i<j by omega) with eq | lt
    · rw [eq]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing _ _ lt)
  have distinct : (starts.flatMap block).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := span i))
      intro d e _ _ ne he
      have same : f (i+(d+1))=f (i+(e+1)) := congrArg Prod.snd he
      have eq := inject same
      exact ne (by omega)
    · apply List.Pairwise.imp_of_mem _ startDistinct
      intro i j _ _ ne x hx y hy same
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      exact ne (inject (congrArg Prod.fst same))
  have admissible : ∀ r ∈ starts.flatMap block,
      P r.1 ∧ P r.2 ∧ r.1<r.2 ∧ r.2≤r.1+H := by
    intro r hr
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have small := List.mem_range.mp hd
    have right := weak (show i+(d+1) ≤ i+span i by omega)
    exact ⟨support _,support _,increasing _ _ (by omega),Nat.le_trans right (short _ hi)⟩
  have separated : ∀ x ∈ old, ∀ r ∈ starts.flatMap block, x<r.1 := by
    intro x hx r hr
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    exact separate x hx i hi
  have size (is : List Nat) : (is.flatMap block).length=(is.map span).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, block, List.length_map,
        List.length_range, List.map_cons, List.sum_cons] at ih ⊢
      omega
  simpa only [size] using NearDifferenceCapacity.near_pair_capacity P uniq old
    (starts.flatMap block) H oldDistinct distinct oldSupport admissible separated

end Erdos41.RankGapPacking
#print axioms Erdos41.RankGapPacking.rank_window_budget
