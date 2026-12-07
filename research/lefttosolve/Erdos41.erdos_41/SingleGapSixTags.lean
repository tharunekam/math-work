module
prelude
public import ListTripleBridge
public import Init.Data.Fin.Iterate
public import Init.Data.List.FinRange
public import Init.Data.List.Nat.Sum
public import Init.Grind
public import Init.GrindInstances.Ring.Nat

@[expose] public section
namespace Erdos41.SingleGapSixTags

def code (i : Fin 6) : Nat := [1,7,49,343,2401,2017][i]
def positive : List (Fin 6) := [0,1,4]
def negative : List (Fin 6) := [2,3,5]
noncomputable def tuples := (List.finRange 6).flatMap fun i =>
  (List.finRange 6).flatMap fun j => (List.finRange 6).map fun k => [i,j,k]

def representative : Nat → List (Fin 6)
  | 3 => [0, 0, 0]
  | 9 => [0, 0, 1]
  | 15 => [0, 1, 1]
  | 21 => [1, 1, 1]
  | 51 => [0, 0, 2]
  | 57 => [0, 1, 2]
  | 63 => [1, 1, 2]
  | 99 => [0, 2, 2]
  | 105 => [1, 2, 2]
  | 147 => [2, 2, 2]
  | 345 => [0, 0, 3]
  | 351 => [0, 1, 3]
  | 357 => [1, 1, 3]
  | 393 => [0, 2, 3]
  | 399 => [1, 2, 3]
  | 441 => [2, 2, 3]
  | 687 => [0, 3, 3]
  | 693 => [1, 3, 3]
  | 735 => [2, 3, 3]
  | 1029 => [3, 3, 3]
  | 2019 => [0, 0, 5]
  | 2025 => [0, 1, 5]
  | 2031 => [1, 1, 5]
  | 2067 => [0, 2, 5]
  | 2073 => [1, 2, 5]
  | 2115 => [2, 2, 5]
  | 2361 => [0, 3, 5]
  | 2367 => [1, 3, 5]
  | 2403 => [0, 0, 4]
  | 2415 => [1, 1, 4]
  | 2451 => [0, 2, 4]
  | 2457 => [1, 2, 4]
  | 2499 => [2, 2, 4]
  | 2703 => [3, 3, 5]
  | 2745 => [0, 3, 4]
  | 2751 => [1, 3, 4]
  | 2793 => [2, 3, 4]
  | 3087 => [3, 3, 4]
  | 4035 => [0, 5, 5]
  | 4041 => [1, 5, 5]
  | 4083 => [2, 5, 5]
  | 4377 => [3, 5, 5]
  | 4419 => [0, 4, 5]
  | 4425 => [1, 4, 5]
  | 4467 => [2, 4, 5]
  | 4761 => [3, 4, 5]
  | 4803 => [0, 4, 4]
  | 4809 => [1, 4, 4]
  | 4851 => [2, 4, 4]
  | 5145 => [3, 4, 4]
  | 6051 => [5, 5, 5]
  | 6435 => [4, 5, 5]
  | 6819 => [4, 4, 5]
  | 7203 => [4, 4, 4]
  | _ => []

def decoded (x : List (Fin 6)) : Prop :=
  if (x.map code).sum=2409 then x.Perm positive ∨ x.Perm negative
  else x.Perm (representative ((x.map code).sum))
instance (x : List (Fin 6)) : Decidable (decoded x) := by unfold decoded; infer_instance

set_option maxRecDepth 10000 in
theorem table : ∀x∈tuples,decoded x := by decide +kernel

private theorem triple (i j k : Fin 6) : [i,j,k]∈tuples := by
  simp [tuples]

theorem classify (i j k a b c : Fin 6)
    (same : code i+code j+code k=code a+code b+code c) :
    [i,j,k].Perm [a,b,c] ∨ ([i,j,k].Perm positive ∧ [a,b,c].Perm negative) ∨
      ([i,j,k].Perm negative ∧ [a,b,c].Perm positive) := by
  let x := [i,j,k]
  let y := [a,b,c]
  have align : (x.map code).sum=(y.map code).sum := by
    simpa only [x,y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using same
  have left := table x (triple i j k)
  have right := table y (triple a b c)
  unfold decoded at left right
  rw [align] at left
  rcases Classical.em ((y.map code).sum=2409) with exceptional|exceptional
  · rw [if_pos exceptional] at left right
    rcases left with lp|ln <;> rcases right with rp|rn
    · exact Or.inl (lp.trans rp.symm)
    · exact Or.inr (Or.inl ⟨lp,rn⟩)
    · exact Or.inr (Or.inr ⟨ln,rp⟩)
    · exact Or.inl (ln.trans rn.symm)
  · rw [if_neg exceptional] at left right
    exact Or.inl (left.trans right.symm)

end Erdos41.SingleGapSixTags
#print axioms Erdos41.SingleGapSixTags.classify
