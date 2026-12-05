module

prelude
public import FrontierDecision
public import FrontierPositions
public import Init.Data.List.OfFn

@[expose] public section

namespace Erdos41.FrontierIndex

/-- A finite, strictly increasing indexed row under the one-based deadlines. -/
def ExistsRow (deadline : Nat → Nat) (n : Nat) : Prop :=
  ∃ f : (i : Fin n) → Fin (deadline (i.val+1)+1),
    (∀ i j, i<j → (f i).val<(f j).val) ∧
    PrefixTransplant.B3 (fun x => ∃ i, (f i).val=x)

private theorem list_iff (deadline : Nat → Nat) (n : Nat) :
    (∃ xs : List Nat, xs.length=n ∧ RootedFrontier.Follows deadline 0 [] xs ∧
      PrefixTransplant.B3 (fun a => a∈xs)) ↔ ExistsRow deadline n := by
  constructor
  · rintro ⟨l,hl,hf,hB⟩
    have both := (FrontierPositions.follows_iff deadline 0 [] l (by simp)).mp hf
    have ordered : l.Pairwise (· < ·) := by simpa using both.1
    have idx (i : Fin n) : i.val<l.length := by simp [hl]
    let f : (i : Fin n) → Fin (deadline (i.val+1)+1) := fun i => ⟨l[i.val]'(idx i),
      Nat.lt_succ_of_le (by simpa [idx i] using both.2 i.val (idx i))⟩
    have mem (a : Nat) : (∃ i, (f i).val=a) ↔ a∈l := by
      constructor
      · rintro ⟨i,rfl⟩
        exact List.mem_iff_getElem.mpr ⟨i.val,idx i,rfl⟩
      · intro hm
        obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨j,by simpa [hl] using hj⟩,eq⟩
    refine ⟨f,?_,?_⟩
    · intro i j h
      exact (List.pairwise_iff_getElem.mp ordered) i.val j.val (idx i) (idx j) h
    · simpa only [mem] using hB
  · rintro ⟨f,strict,hB⟩
    let l := List.ofFn fun i => (f i).val
    have len : l.length=n := by simp [l]
    have ordered : l.Pairwise (· < ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      have ni : i<n := by simpa [len] using hi
      have nj : j<n := by simpa [len] using hj
      simpa [l] using strict ⟨i,ni⟩ ⟨j,nj⟩ lt
    refine ⟨l,len,(FrontierPositions.follows_iff deadline 0 [] l (by simp)).mpr ⟨by simpa using ordered,?_⟩,?_⟩
    · intro i hi
      have ni : i<n := by simpa [len] using hi
      have v := Nat.le_of_lt_succ (f ⟨i,ni⟩).isLt
      simpa [l,hi,ni] using v
    · simpa only [l,List.mem_ofFn] using hB

/-- The empty-seed exact bitset search returns true precisely when the finite
indexed deadline row fails to exist. -/
theorem empty_iff (deadline : Nat → Nat) (n : Nat) :
    FrontierCandidates.empty deadline n 0 []=true ↔ ¬ ExistsRow deadline n := by
  have seed : PrefixTransplant.B3 (fun a => a∈([] : List Nat)) := by
    intro l r hl _ len _ _
    cases l with
    | nil => simp at len
    | cons a l => exact False.elim (by simpa using hl a (by simp))
  rw [FrontierDecision.empty_iff deadline n 0 [] (by simp) seed]
  simpa only [List.append_nil,List.mem_reverse] using not_congr (list_iff deadline n)

end Erdos41.FrontierIndex
#print axioms Erdos41.FrontierIndex.empty_iff
