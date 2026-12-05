import Typed138

/-! Compare a list of distinct original red positions to a translated prefix count. -/

namespace Green17Prefix138
open Green17Prefix204

theorem count_filter (f : Nat → Bool) (s n : Nat) :
    count f s n=((List.range n).filter (fun j => f (s+j))).length := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append]
    cases bit : f (s+n) <;> simp [count,ih,bit]

theorem count_of_original_points (f : Nat → Bool) (s w : Nat) (xs : List Nat)
    (nd : xs.Nodup) (points : ∀ i ∈ xs, s≤i ∧ i<s+w ∧ f i=true) : xs.length≤count f s w := by
  let ys := xs.map (fun i => i-s)
  have yn : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro a b ha hb ne eqn
    apply ne
    have l := (points a ha).1
    have r := (points b hb).1
    omega
  have sub : ys ⊆ (List.range w).filter (fun j => f (s+j)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨lo,lim,bit⟩ := points i hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by rwa [show s+(i-s)=i by omega]⟩
  have bound := yn.length_le_of_subset sub
  simpa [ys,count_filter] using bound

theorem translated (f : Nat → Bool) (o s n : Nat) :
    count (fun j => f (o+j)) s n=count f (o+s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count,ih,Nat.add_assoc]

#print axioms count_of_original_points
#print axioms translated
end Green17Prefix138
