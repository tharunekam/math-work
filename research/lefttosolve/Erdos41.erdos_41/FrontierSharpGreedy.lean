module
prelude
public import FrontierSignedPatterns
public import FrontierMultisetCount

@[expose] public section
namespace Erdos41.FrontierSharpGreedy
open FrontierGreedyGrowth FrontierBackwardGreedy FrontierSignedPatterns FrontierMultisetCount

def decode5 (l : List Nat) : List Nat :=
  values (value l[0]!) (value l[1]!) (value l[2]!) (value l[3]!) (value l[4]!)

def decode4 (l : List Nat) : Nat :=
  (value l[1]!+value l[2]!+value l[3]!-value l[0]!)/2

def cover (n : Nat) : List Nat :=
  ((List.range n).map value ++ (tuples 5 n).flatMap decode5) ++ (tuples 4 n).map decode4

private theorem flat_length (ls : List (List Nat)) : (ls.flatMap decode5).length=4*ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (decode5 l ++ ls.flatMap decode5).length=4*(ls.length+1)
    rw [List.length_append,ih]
    change 4+4*ls.length=4*(ls.length+1)
    omega

theorem cover_length (n : Nat) : (cover n).length = n+4*count 5 n+count 4 n := by
  simp only [cover,List.length_append,List.length_map,List.length_range,flat_length,cardinal]

private theorem rank {i j : Nat} (le : value i≤value j) : i≤j := by
  by_cases h : i≤j
  · exact h
  have := strict j i (by omega)
  omega

private theorem rank_lt {i j : Nat} (lt : value i<value j) : i<j := by
  have h := rank (Nat.le_of_lt lt)
  by_cases eq : i=j
  · subst i; omega
  · omega

private theorem four_mem {a b c d n : Nat} (ab : a≤b) (bc : b≤c) (cd : c≤d) (dn : d<n) :
    [a,b,c,d]∈tuples 4 n := by
  apply append_mem (t:=[a,b,c]) dn
  apply append_mem (t:=[a,b]) (by omega)
  apply append_mem (t:=[a]) (by omega)
  apply append_mem (t:=[]) (by omega)
  simp [tuples]

private theorem five_mem {a b c d e n : Nat} (ab : a≤b) (bc : b≤c) (cd : c≤d) (de : d≤e) (en : e<n) :
    [a,b,c,d,e]∈tuples 5 n :=
  append_mem (t:=[a,b,c,d]) en (four_mem ab bc cd (by omega))

private theorem covers (n x : Nat) (small : x<value n) : x∈cover n := by
  by_cases mem : Member x
  · obtain ⟨i,rfl⟩ := mem
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (rank_lt small),rfl⟩))
  rcases greedy mem with
    ⟨a,b,c,d,e,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩,⟨m,rfl⟩,ij,jk,kl,lm,mx,expr⟩ |
    ⟨a,b,c,d,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩,ij,jk,kl,lx,expr⟩
  · apply List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr ⟨[i,j,k,l,m],five_mem (rank ij) (rank jk) (rank kl) (rank lm)
      (rank_lt (Nat.lt_trans mx small)),expr⟩
  · apply List.mem_append_right _
    exact List.mem_map.mpr ⟨[i,j,k,l],four_mem (rank ij) (rank jk) (rank kl)
      (rank_lt (Nat.lt_trans lx small)),expr.symm⟩

/-- The fifth-order term counts only four signed values per unordered
five elements with repetition. The fourth-order term counts one per four. -/
theorem value_count (n : Nat) : value n≤n+4*count 5 n+count 4 n := by
  have h : List.range (value n) ⊆ cover n := fun x hx => covers n x (List.mem_range.mp hx)
  have card := List.nodup_range.length_le_of_subset h
  simpa only [List.length_range,cover_length] using card

/-- The greedy n-th coordinate has leading quintic coefficient at most 1/30.
Both sides are represented as integers without asymptotic notation. -/
theorem polynomial (n : Nat) :
    120*value n≤120*n+4*(n*(n+1)*(n+2)*(n+3)*(n+4))+5*(n*(n+1)*(n+2)*(n+3)) := by
  have e5 := numerator 5 n
  have e4 := numerator 4 n
  change 120*count 5 n=n*((n+1)*((n+2)*((n+3)*((n+4)*1)))) at e5
  change 24*count 4 n=n*((n+1)*((n+2)*((n+3)*1))) at e4
  simp only [Nat.mul_one,←Nat.mul_assoc] at e5 e4
  have bound := Nat.mul_le_mul_left 120 (value_count n)
  rw [Nat.mul_add,Nat.mul_add] at bound
  have p5 : 120*(4*count 5 n)=4*(120*count 5 n) := by ac_rfl
  have p4 : 120*count 4 n=5*(24*count 4 n) := by omega
  rwa [p5,p4,e5,e4] at bound

end Erdos41.FrontierSharpGreedy
#print axioms Erdos41.FrontierSharpGreedy.cover_length
#print axioms Erdos41.FrontierSharpGreedy.value_count
#print axioms Erdos41.FrontierSharpGreedy.polynomial

