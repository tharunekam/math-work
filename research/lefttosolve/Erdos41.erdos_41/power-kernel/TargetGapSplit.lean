module
prelude
public import TargetGapSides

@[expose] public section
namespace Erdos41.TargetGapSplit
open TargetGapCertificate TargetGapWalk TargetGapPaths TargetGapSides

private theorem mass_append (F : Nat) (b : Bool) (xs ys : List Step) :
    mass F b (xs++ys)=mass F b xs+mass F b ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass,ih,Nat.add_assoc]

theorem raw_append (F : Nat) (xs ys : List Step) : raw F (xs++ys)=raw F xs+raw F ys := by
  simp only [raw,mass_append,Int.natCast_add]
  omega

def Clean (F : Nat) (ts : List Step) : Prop :=
  ∀ pre post,ts=pre++post → pre≠[] → raw F pre≠0

/-- An eight-term disjoint signed relation either avoids every zero
prefix, or has a nonempty suffix of at most three atoms carrying the
entire nonzero raw value. -/
theorem split (F : Nat) (ts : List Step) (len : ts.length≤8)
    (cap : ∀u∈ts,u.gap≤F) (colors : SameGap ts) (nonzero : raw F ts≠0) :
    Clean F ts ∨ ∃ pre rest,ts=pre++rest ∧ 5≤pre.length ∧ rest≠[] ∧
      rest.length≤3 ∧ raw F ts=raw F rest := by
  by_cases hit : ∃ pre rest,ts=pre++rest ∧ pre≠[] ∧ raw F pre=0
  · obtain ⟨pre,rest,he,ne,zero⟩:=hit
    have sub (v : Step) (hv : v∈pre) : v∈ts := by
      rw [he]
      exact List.mem_append_left _ hv
    have budget:=vanishing_budget F pre ne (fun u hu=>cap u (sub u hu))
      (fun u hu v hv=>colors u (sub u hu) v (sub v hv)) zero
    have value : raw F ts=raw F rest := by rw [he,raw_append,zero,Int.zero_add]
    have rn : rest≠[] := by
      intro nil
      subst rest
      exact nonzero value
    rw [he,List.length_append] at len
    exact Or.inr ⟨pre,rest,he,budget.1,rn,by omega,value⟩
  · exact Or.inl (fun pre rest he ne zero=>hit ⟨pre,rest,he,ne,zero⟩)

/-- Relations on at most four atoms have no nonempty zero prefix. -/
theorem short_clean (F : Nat) (ts : List Step) (len : ts.length≤4)
    (cap : ∀u∈ts,u.gap≤F) (colors : SameGap ts) : Clean F ts := by
  intro pre rest he ne zero
  have sub (v : Step) (hv : v∈pre) : v∈ts := by
    rw [he]
    exact List.mem_append_left _ hv
  have budget:=vanishing_budget F pre ne (fun u hu=>cap u (sub u hu))
    (fun u hu v hv=>colors u (sub u hu) v (sub v hv)) zero
  rw [he,List.length_append] at len
  omega

theorem initial_no_zero (k F : Nat) (ts : List Step) (clean : Clean F (⟨0,true⟩::ts)) :
    NoZero F ⟨k,0,1,1,0,true⟩ ts := by
  intro pre post he
  rw [root_total]
  exact clean (⟨0,true⟩::pre) post (by rw [he]; rfl) (by simp)

end Erdos41.TargetGapSplit
#print axioms Erdos41.TargetGapSplit.split
#print axioms Erdos41.TargetGapSplit.short_clean
#print axioms Erdos41.TargetGapSplit.initial_no_zero
