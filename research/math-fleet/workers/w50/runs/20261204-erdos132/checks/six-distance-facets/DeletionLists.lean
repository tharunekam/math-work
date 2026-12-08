import DeletionAverages

namespace Erdos132.SixColourFacets

/-- Sum a common affine inequality over a list of nonnegative counts. -/
private theorem sum_affine_le (xs : List Nat) (a b c d : Nat)
    (pointwise : ∀ x ∈ xs, a*x + b ≤ c*x + d) :
    a*xs.sum + xs.length*b ≤ c*xs.sum + xs.length*d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := pointwise x (by simp)
    have tail := ih (fun k hk => pointwise k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

/-- The catalogue of an actual nonempty list of deletion counts must bracket
its total, even if several vertices give the same count. -/
theorem brackets_of_counts (n : Nat) (positive : 0 < n) (values allowed : List Nat)
    (len : values.length = n) (mem : ∀ k ∈ values, k ∈ allowed) :
    brackets n values.sum allowed = true := by
  have lower : ∃ x ∈ values, n*x ≤ values.sum := by
    apply Classical.byContradiction
    intro h
    have each (x : Nat) (hx : x ∈ values) : 0*x + (values.sum+1) ≤ n*x+0 := by
      have bad : ¬ n*x ≤ values.sum := fun t => h ⟨x,hx,t⟩
      omega
    have total := sum_affine_le values 0 (values.sum+1) n 0 each
    simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_zero,Nat.add_zero,len,Nat.mul_succ] at total
    omega
  have upper : ∃ x ∈ values, values.sum ≤ n*x := by
    apply Classical.byContradiction
    intro h
    have each (x : Nat) (hx : x ∈ values) : n*x+1 ≤ 0*x+values.sum := by
      have bad : ¬ values.sum ≤ n*x := fun t => h ⟨x,hx,t⟩
      omega
    have total := sum_affine_le values n 1 0 values.sum each
    simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_one,len] at total
    omega
  obtain ⟨v,hv,lo⟩ := lower
  obtain ⟨w,hw,hi⟩ := upper
  have l : allowed.any (fun x => decide (n*x ≤ values.sum)) = true :=
    List.any_eq_true.mpr ⟨v,mem v hv,by simpa using lo⟩
  have u : allowed.any (fun x => decide (values.sum ≤ n*x)) = true :=
    List.any_eq_true.mpr ⟨w,mem w hw,by simpa using hi⟩
  simp [brackets,l,u]

theorem no_thirteen_deletion_list (q : Fin 7) (r : Fin 14)
    (five : 5 ≤ q.val) (positive : 1 ≤ r.val) (values : List Nat)
    (len : values.length = 13) (sum : values.sum = 11*r.val)
    (covered : ∀ x ∈ values, x ∈ candidates13 q.val r.val) : False := by
  have good := brackets_of_counts 13 (by decide) values _ len covered
  rw [sum,no_thirteen_one_rare_average q r five positive] at good
  contradiction

theorem no_fourteen_deletion_list (r : Fin 15) (m : Fin 32)
    (positive : 1 ≤ r.val) (common : 15 ≤ m.val) (budget : r.val+m.val+60 ≤ 91)
    (values : List (Nat × Nat)) (len : values.length = 14)
    (rareSum : (values.map Prod.fst).sum = 12*r.val)
    (highSum : (values.map Prod.snd).sum = 12*m.val)
    (covered : ∀ z ∈ values, z ∈ candidates14 r.val m.val) : False := by
  let pairs := candidates14 r.val m.val
  have projected (f : Nat × Nat → Nat) (x : Nat) (hx : x ∈ values.map f) :
      x ∈ pairs.map f := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨z,covered z hz,rfl⟩
  have lo := brackets_of_counts 14 (by decide) (values.map Prod.fst) (pairs.map Prod.fst)
    (by simpa using len) (projected Prod.fst)
  have hi := brackets_of_counts 14 (by decide) (values.map Prod.snd) (pairs.map Prod.snd)
    (by simpa using len) (projected Prod.snd)
  rw [rareSum] at lo
  rw [highSum] at hi
  have bad := no_fourteen_one_rare_averages r m positive common budget
  change (brackets 14 (12*r.val) (pairs.map Prod.fst) &&
    brackets 14 (12*m.val) (pairs.map Prod.snd)) = false at bad
  simp [lo,hi] at bad

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.no_thirteen_deletion_list
#print axioms Erdos132.SixColourFacets.no_fourteen_deletion_list
