prelude
import PrefixSumDefect

namespace DenseSidon.Sparse
open DenseSidon.Greedy

private theorem represented {xs : List Nat} {s : Nat} (mem : s∈pairSums xs) :
    ∃ a, a∈xs ∧ ∃ b, b∈xs ∧ s=a+b := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [pairSums,List.mem_append] at mem
    cases mem with
    | inl row =>
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp row
      exact ⟨x,List.mem_cons.mpr (Or.inl rfl),b,hb,eq.symm⟩
    | inr old =>
      obtain ⟨a,ha,b,hb,eq⟩ := ih old
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,eq⟩

private theorem down_nodup (P : Nat → Prop) (n : Nat) : (down P n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    by_cases h : P (n+1)
    · rw [down,if_pos h,List.nodup_cons]
      exact ⟨fun hin => Nat.not_succ_le_self _ (mem_down.mp hin).2.1,ih⟩
    · simpa only [down,if_neg h] using ih

private theorem zero_of_nodup {xs : List Nat} (h : xs.Nodup) : repeats xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    simpa only [repeats,if_neg fresh] using ih tail

/-- On Sidon sets all unordered sums, including the doubles, have a unique
representation on every prefix. Thus the numerical deficit is exactly zero. -/
theorem zero_defect_of_sidon {P : Nat → Prop} (hs : Sidon P) (n : Nat) :
    repeats (pairSums (down P n))=0 := by
  apply zero_of_nodup
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    by_cases h : P (n+1)
    · rw [down,if_pos h,pairSums,List.nodup_append]
      have unique : ((n+1)::down P n).Nodup := by simpa only [down,if_pos h] using down_nodup P (n+1)
      refine ⟨List.Pairwise.map (fun t => n+1+t)
        (fun _ _ ne eq => ne (Nat.add_left_cancel eq)) unique,ih,?_⟩
      intro _ newSum _ oldSum equal
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp newSum
      obtain ⟨u,hu,v,hv,rfl⟩ := represented oldSum
      have uy := (mem_down.mp hu).2
      have vy := (mem_down.mp hv).2
      have py : P y := (List.mem_cons.mp hy).elim (fun e => e ▸ h) (fun m => (mem_down.mp m).2.2)
      rcases hs _ _ _ _ h py uy.2 vy.2 equal with ⟨e,_⟩|⟨e,_⟩ <;> omega
    · simpa only [down,if_neg h] using ih

/-- The observed cardinality less the number of repeated representations.
The latter equals the total number of unordered pairs less the sumset size. -/
def defectBudget (P : Nat → Prop) (N : Nat) : Nat :=
  count P N - repeats (pairSums (down P N))

theorem retained_meets_budget (P : Nat → Prop) (pos : ∀ t, P t → 0<t) (N : Nat) :
    defectBudget P N ≤ count (retained P) N := by
  have exactCount := prefix_count_partition P N
  have bound := lost_le_repeated_sums P pos N
  unfold defectBudget
  omega

def finiteBudget (m : Nat) (D : Nat → Nat) : Prop :=
  ∃ P : Nat → Prop, (∀ t, P t → 0<t ∧ t≤m) ∧ D=defectBudget P

/-- The all-exponents conjecture is equivalent to finding unrestricted finite
sets with enough numerical cardinality left after charging their repeated
unordered pair sums at the scheduled checkpoints. -/
theorem diagonal_sumset_defect_iff_global : Diagonal finiteBudget ↔ Global := by
  constructor
  · rintro ⟨d,grows,finite⟩
    apply diagonal_finite_sidon_iff_global.mp
    refine ⟨d,grows,?_⟩
    intro m
    obtain ⟨_,⟨P,support,rfl⟩,bounds⟩ := finite m
    refine ⟨count (retained P),⟨retained P,fun t ht => support t ht.1,retained_sidon P,rfl⟩,?_⟩
    intro j low degree
    exact Nat.le_trans (bounds j low degree)
      (Nat.pow_le_pow_left (retained_meets_budget P (fun t ht => (support t ht).1) _) _)
  · intro h
    obtain ⟨d,grows,finite⟩ := diagonal_finite_sidon_iff_global.mpr h
    refine ⟨d,grows,?_⟩
    intro m
    obtain ⟨_,⟨P,support,hs,rfl⟩,bounds⟩ := finite m
    refine ⟨count P,⟨P,support,?_⟩,bounds⟩
    funext N
    simp only [defectBudget,zero_defect_of_sidon hs,Nat.sub_zero]

end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.zero_defect_of_sidon
#print axioms DenseSidon.Sparse.retained_meets_budget
#print axioms DenseSidon.Sparse.diagonal_sumset_defect_iff_global
