import Formula204

namespace Green17Prefix204
open Std.Sat

theorem seventeen_from_unsat (checked : formula.Unsat) (f : Nat → Bool)
    (free : ∀ a d, 0<d → a+2*d<204 → f a=true → f (a+d)=true → f (a+2*d)=true → False)
    (hit : ∀ a d, 0<d → a+16*d<204 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true) :
    17 ≤ count f 0 204 := by
  apply Classical.byContradiction
  intro low
  exact excludes_sparse checked f ⟨free,hit,by omega⟩

theorem count_range (f : Nat → Bool) (n : Nat) : count f 0 n = ((List.range n).filter f).length := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append]
    cases bit : f n <;> simp [count,ih,bit]

theorem seventeen_points (checked : formula.Unsat) (f : Nat → Bool)
    (free : ∀ a d, 0<d → a+2*d<204 → f a=true → f (a+d)=true → f (a+2*d)=true → False)
    (hit : ∀ a d, 0<d → a+16*d<204 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true) :
    ∃ xs : List Nat, xs.length=17 ∧ xs.Nodup ∧ ∀ j∈xs, j<204 ∧ f j=true := by
  let points := (List.range 204).filter f
  have bound : 17≤points.length := by simpa [points,count_range] using seventeen_from_unsat checked f free hit
  have nd : points.Nodup := List.nodup_range.filter _
  refine ⟨points.take 17,by rw [List.length_take,Nat.min_eq_left bound],
    nd.sublist (List.take_sublist _ _),?_⟩
  intro j h
  have both := List.mem_filter.mp (List.mem_of_mem_take h : j ∈ (List.range 204).filter f)
  exact ⟨List.mem_range.mp both.1,both.2⟩

#print axioms seventeen_points
end Green17Prefix204
