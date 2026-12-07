module
prelude
public import Init
public import Init.Grind
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.EndpointUnorderedPairs

def order (a b : Nat) : Nat×Nat := if a≤b then (a,b) else (b,a)

def choices : List Nat → List (Nat×Nat)
  | [] => []
  | x::xs => xs.map (order x) ++ choices xs

theorem left_or_right (a b : Nat) : order a b=(a,b) ∨ order a b=(b,a) := by
  by_cases h : a≤b <;> simp [order,h]

theorem contains_first (a b : Nat) : (order a b).1=a ∨ (order a b).2=a := by
  rcases left_or_right a b with h|h <;> rw [h] <;> simp

theorem inject {a b c : Nat} (eq : order a b=order a c) : b=c := by
  rcases left_or_right a b with h|h <;> rcases left_or_right a c with k|k <;>
    rw [h,k] at eq <;> simp_all

theorem inside {s : List Nat} {p : Nat×Nat} (hp : p∈choices s) :
    p.1∈s ∧ p.2∈s := by
  induction s with
  | nil => simp [choices] at hp
  | cons a s ih =>
    rcases List.mem_append.mp hp with new|old
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp new
      rcases left_or_right a b with h|h <;> rw [h] <;> simp [hb]
    · obtain ⟨x,y⟩ := ih old
      exact ⟨List.mem_cons_of_mem a x,List.mem_cons_of_mem a y⟩

theorem ordered {s : List Nat} (nd : s.Nodup) {p : Nat×Nat} (hp : p∈choices s) :
    p.1<p.2 := by
  induction s with
  | nil => simp [choices] at hp
  | cons a s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp hp with new|old
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp new
      have ne : a≠b := by
        intro eq
        subst b
        exact fresh hb
      by_cases h : a≤b
      · rw [order,if_pos h]
        exact Nat.lt_of_le_of_ne h ne
      · rw [order,if_neg h]
        exact Nat.lt_of_not_ge h
    · exact ih tail old

theorem distinct {s : List Nat} (nd : s.Nodup) : (choices s).Nodup := by
  induction s with
  | nil => simp [choices]
  | cons a s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨?_,ih tail,?_⟩
    · apply List.pairwise_map.mpr
      exact tail.imp (fun h e => h (inject e))
    · intro p hp q hq eq
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
      have old := inside hq
      rw [←eq] at old
      rcases contains_first a b with h|h
      · exact fresh (h ▸ old.1)
      · exact fresh (h ▸ old.2)

theorem count (s : List Nat) : 2*(choices s).length+s.length=s.length^2 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    simp only [choices,List.length_append,List.length_map,List.length_cons]
    grind only

end Erdos41.EndpointUnorderedPairs
#print axioms Erdos41.EndpointUnorderedPairs.ordered
#print axioms Erdos41.EndpointUnorderedPairs.distinct
#print axioms Erdos41.EndpointUnorderedPairs.count
