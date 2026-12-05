module
prelude
public import TargetGapSides

@[expose] public section
namespace Erdos41.TargetGapRender
open TargetGapWalk TargetGapSides

def tag (F : Nat) (b : Bool) (e : Nat) : Step := ⟨F-e,b⟩

private theorem filtered (F : Nat) (b : Bool) (ts : List Step) :
    side F b ts=(ts.filter (fun u=>u.plus==b)).map (fun u=>F-u.gap) := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    by_cases eq : u.plus=b <;> simp [side,eq,ih]

private theorem congr_perm (F : Nat) (b : Bool) {us vs : List Step} (eq : us.Perm vs) :
    (side F b us).Perm (side F b vs) := by
  rw [filtered,filtered]
  exact (eq.filter _).map _

private theorem append (F : Nat) (b : Bool) (xs ys : List Step) :
    side F b (xs++ys)=side F b xs++side F b ys := by
  simp [filtered,List.filter_append]

private theorem read (F : Nat) (b c : Bool) (xs : List Nat) (cap : ∀e∈xs,e≤F) :
    side F b (xs.map (tag F c))=(if c=b then xs else []) := by
  induction xs with
  | nil => simp [side]
  | cons e xs ih =>
    have he:=cap e (by simp)
    have tail:=ih (fun u hu=>cap u (List.mem_cons_of_mem e hu))
    have back : F-(F-e)=e := by omega
    cases b <;> cases c <;> simp [side,tag,back] at tail ⊢ <;> exact tail

/-- Every two lists of indices with the largest index on the positive
side admit an ordered signed-gap presentation. The two recovered lists
match the original lists as multisets, including multiplicities. -/
theorem render (F : Nat) (xs ys : List Nat) (topL : F∈xs)
    (cx : ∀e∈xs,e≤F) (cy : ∀e∈ys,e≤F) :
    ∃ts : List Step,
      (∀u∈(⟨0,true⟩:Step)::ts,u.gap≤F) ∧
      ((⟨0,true⟩:Step)::ts).Pairwise (fun u v=>u.gap≤v.gap) ∧
      (side F true (⟨0,true⟩::ts)).Perm xs ∧ (side F false (⟨0,true⟩::ts)).Perm ys := by
  let xr:=xs.erase F
  let input:=(xr.map (tag F true))++(ys.map (tag F false))
  let cmp (u v : Step):=decide (u.gap≤v.gap)
  let ts:=input.mergeSort cmp
  have p : ts.Perm input := List.mergeSort_perm input cmp
  have sorted : ts.Pairwise (fun u v=>u.gap≤v.gap) := by
    have law:=List.pairwise_mergeSort (le:=cmp)
      (fun u v w h h'=>by simp [cmp] at * <;> omega) (fun u v=>by simp [cmp] <;> omega) input
    simpa [ts,cmp] using law
  have bound (e : Nat) (he : e∈xr) : e≤F := cx e (List.mem_of_mem_erase he)
  have src (b : Bool) : side F b input=(if true=b then xr else [])++(if false=b then ys else []) := by
    rw [show input=xr.map (tag F true)++ys.map (tag F false) from rfl,
      append,read F b true xr bound,read F b false ys cy]
  have pos:=congr_perm F true p
  have neg:=congr_perm F false p
  rw [src] at pos neg
  simp only [if_true,Bool.false_eq_true,if_false,List.append_nil,Bool.true_eq_false,List.nil_append] at pos neg
  have erased : xs.Perm (F::xr) := List.perm_cons_erase topL
  refine ⟨ts,?_,List.pairwise_cons.mpr ⟨fun u _=>Nat.zero_le _,sorted⟩,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact Nat.zero_le _
    · have inSrc:=p.mem_iff.mp hu
      rcases List.mem_append.mp inSrc with hx|hy
      · obtain ⟨e,_,rfl⟩:=List.mem_map.mp hx
        exact Nat.sub_le .. 
      · obtain ⟨e,_,rfl⟩:=List.mem_map.mp hy
        exact Nat.sub_le .. 
  · simpa only [side,if_true,Nat.sub_zero] using (pos.cons F).trans erased.symm
  · simpa only [side,Bool.true_eq_false,if_false] using neg

end Erdos41.TargetGapRender
#print axioms Erdos41.TargetGapRender.render
