import Init.Data.List.Lemmas

namespace Erdos132.LabelledOrbit

def indexOf [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b::rest => if a=b then 0 else 1+indexOf a rest

def consume [DecidableEq α] (seen : List α) (acc : Nat) : List α → Nat
  | [] => acc
  | x::xs =>
    let i := indexOf x seen
    let next := if i<seen.length then seen else seen++[x]
    consume next (8*acc+i) xs

def key [DecidableEq α] (xs : List α) := consume [] 0 xs

theorem index_map [DecidableEq α] [DecidableEq β] (f : α → β) (inj : Function.Injective f)
    (x : α) (xs : List α) : indexOf (f x) (xs.map f)=indexOf x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases eqn : x=y
    · simp [indexOf,eqn]
    · have ne : f x≠f y := fun e=>eqn (inj e)
      simp [indexOf,eqn,ne,ih]

theorem consume_map [DecidableEq α] [DecidableEq β] (f : α → β) (inj : Function.Injective f)
    (seen xs : List α) (acc : Nat) : consume (seen.map f) acc (xs.map f)=consume seen acc xs := by
  induction xs generalizing seen acc with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,consume,index_map f inj,List.length_map]
    by_cases present : indexOf y seen < seen.length
    · simpa only [if_pos present] using ih seen (8*acc+indexOf y seen)
    · simpa only [if_neg present,List.map_append,List.map_cons,List.map_nil] using
        ih (seen++[y]) (8*acc+indexOf y seen)

theorem key_map [DecidableEq α] [DecidableEq β] (f : α → β) (inj : Function.Injective f)
    (xs : List α) : key (xs.map f)=key xs := consume_map f inj [] xs 0
end Erdos132.LabelledOrbit
#print axioms Erdos132.LabelledOrbit.key_map
