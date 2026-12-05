module
prelude
public import TargetGapFloorBounds
public import TargetGapSplit
public import TargetGapFastEvaluator

@[expose] public section
namespace Erdos41.TargetGapRootBounds
open TargetGapCertificate TargetGapWalk TargetGapPaths TargetGapFloorBounds TargetGapSplit TargetGapSides

/-- The complete small tree has only eight signed partial states. -/
theorem three : Certified ⟨4*2^14,3^14,none⟩ ⟨2,0,1,1,0,true⟩ :=
  TargetGapEvaluator.sound _ 38 2 _ (by decide +kernel)

/-- A clean signed exponent list is directly covered by the certified
root, including equal adjacent exponents with repeated summands. -/
theorem bound (h d F k : Nat) (limit : Option Nat) (ts : List Step)
    (cert : Certified ⟨h*2^d,3^d,limit⟩ ⟨k,0,1,1,0,true⟩) (later : d≤F)
    (len : ts.length≤k) (top : ∀u∈ts,u.gap≤F)
    (ord : ts.Pairwise (fun u v=>u.gap≤v.gap))
    (col : SameGap (⟨0,true⟩::ts))
    (cs : ∀n,limit=some n→count true (⟨0,true⟩::ts)≤n ∧ count false (⟨0,true⟩::ts)≤n)
    (clean : Clean F (⟨0,true⟩::ts)) : h*2^F≤(raw F (⟨0,true⟩::ts)).natAbs := by
  rw [←root_total k F ts]
  apply walk_bound h d F limit _ ts later cert
  apply feasible_of_prefixes
  · exact Nat.zero_le _
  · exact len
  · exact fun u hu=>⟨Nat.zero_le _,top u hu⟩
  · exact ord
  · exact fun u hu v hv=>col u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
  · intro n condition u hu gap
    exact col u (List.mem_cons_of_mem _ hu) ⟨0,true⟩ (by simp) gap
  · intro n condition
    have c:=cs n condition
    simpa [count] using c
  · exact initial_no_zero k F ts clean

end Erdos41.TargetGapRootBounds
#print axioms Erdos41.TargetGapRootBounds.three
#print axioms Erdos41.TargetGapRootBounds.bound
