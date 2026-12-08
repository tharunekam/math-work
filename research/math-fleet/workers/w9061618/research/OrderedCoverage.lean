prelude
import CubicCounting

namespace DenseSidon.Greedy

/-- A skipped x has a representation with its subtracted summand strictly
smaller than both positive summands. The positive summands may coincide. -/
theorem skipped_representation (n : Nat) (miss : ¬union (n+1)) :
    ∃ a b c : Nat, stage n a ∧ stage n b ∧ stage n c ∧
      a < b ∧ b ≤ c ∧ n+1+a=b+c := by
  have obs : Obstructs (stage n) (n+1) := by
    by_cases h : Obstructs (stage n) (n+1)
    · exact h
    · exact False.elim (miss ⟨n+1,Or.inr ⟨rfl,h⟩⟩)
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := obs
  have bu := (occurs_below hb).2
  have cu := (occurs_below hc).2
  by_cases bc : b ≤ c
  · exact ⟨a,b,c,ha,hb,hc,by omega,bc,e⟩
  · exact ⟨a,c,b,ha,hc,hb,by omega,by omega,by omega⟩

/-- A list of pairwise sums, including the diagonal, with a single orientation. -/
def pairSums : List Nat → List Nat
  | [] => []
  | x::xs => ((x::xs).map (fun y => x+y)) ++ pairSums xs

theorem sum_mem {xs : List Nat} {b c : Nat} (hb : b∈xs) (hc : c∈xs) :
    b+c ∈ pairSums xs := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
    rw [pairSums,List.mem_append]
    rcases List.mem_cons.mp hb with e | hb
    · exact Or.inl (List.mem_map.mpr ⟨c,hc,by rw [e]⟩)
    · rcases List.mem_cons.mp hc with e | hc
      · exact Or.inl (List.mem_map.mpr ⟨b,List.mem_cons_of_mem x hb,by rw [e,Nat.add_comm]⟩)
      · exact Or.inr (ih hb hc)

/-- List of values x-1 from triples a<b≤c. The input is in increasing order. -/
def orderedValues : List Nat → List Nat
  | [] => []
  | a::xs => (a-1)::(((pairSums xs).map (fun s => s-a-1)) ++ orderedValues xs)

theorem self_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x-1 ∈ orderedValues xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e | h
    · exact List.mem_cons.mpr (Or.inl (by rw [e]))
    · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (ih h))))

theorem triple_mem {xs : List Nat} (hs : xs.Pairwise (· < ·)) {a b c : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (ab : a < b) (ac : a < c) :
    b+c-a-1 ∈ orderedValues xs := by
  induction xs with
  | nil => cases ha
  | cons h t ih =>
    have head := (List.pairwise_cons.mp hs).1
    have tail := (List.pairwise_cons.mp hs).2
    apply List.mem_cons.mpr
    apply Or.inr
    apply List.mem_append.mpr
    rcases List.mem_cons.mp ha with ah | atail
    · have bt : b ∈ t := (List.mem_cons.mp hb).resolve_left (by omega)
      have ct : c ∈ t := (List.mem_cons.mp hc).resolve_left (by omega)
      exact Or.inl (List.mem_map.mpr ⟨b+c,sum_mem bt ct,by rw [ah]⟩)
    · have ha' := head a atail
      have bt : b ∈ t := (List.mem_cons.mp hb).resolve_left (by omega)
      have ct : c ∈ t := (List.mem_cons.mp hc).resolve_left (by omega)
      exact Or.inr (ih tail atail bt ct)

theorem ordered_cover (N : Nat) : List.range N ⊆ orderedValues (members N) := by
  intro i hi
  have cutoff : i < N := List.mem_range.mp hi
  by_cases keep : union (i+1)
  · have h := self_mem ((member_iff (N := N) (x := i+1)).mpr ⟨by omega,keep⟩)
    simpa using h
  · obtain ⟨a,b,c,ha,hb,hc,ab,bc,eq⟩ := skipped_representation i keep
    have saved {x} (hx : stage i x) : x ∈ members N :=
      member_iff.mpr ⟨Nat.le_trans (occurs_below hx).2 (Nat.le_of_lt cutoff),i,hx⟩
    have sorted : (members N).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have h := triple_mem sorted (saved ha) (saved hb) (saved hc) ab (by omega)
    have val : b+c-a-1 = i := by omega
    simpa only [val] using h

private theorem pair_size (xs : List Nat) :
    2*(pairSums xs).length = xs.length*(xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairSums,List.length_append,List.length_map,List.length_cons,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

private theorem ordered_size (xs : List Nat) :
    6*(orderedValues xs).length = xs.length^3+5*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hp := pair_size xs
    simp only [orderedValues,List.length_append,List.length_cons,List.length_map,Nat.pow_succ,
      Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

/-- Strict coverage counts each unordered positive pair once and subtracts only
a smaller member, giving the improvement 6 N ≤ M³ + 5M at every cutoff. -/
theorem sharp_cubic_count (N : Nat) :
    6*N ≤ (members N).length^3 + 5*(members N).length := by
  have cover := List.nodup_range.length_le_of_subset (ordered_cover N)
  rw [List.length_range] at cover
  rw [← ordered_size]
  exact Nat.mul_le_mul_left _ cover

end DenseSidon.Greedy
#print axioms DenseSidon.Greedy.skipped_representation

#print axioms DenseSidon.Greedy.sharp_cubic_count
