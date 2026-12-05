module
prelude
public import Init

@[expose] public section
namespace Erdos41.ExtremalCounts

/-- A distinguished low element forces its whole deficit from the upper
endpoint on every occurrence, regardless of all other locations. -/
theorem upper (f : Nat → Nat) (x U : Nat) (xs : List Nat) (lo : f x≤U)
    (range : ∀ y∈xs, f y≤U) :
    (xs.map f).sum+xs.count x*(U-f x)≤xs.length*U := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have rest := ih (fun z hz => range z (List.mem_cons_of_mem y hz))
    have val := range y (by simp)
    by_cases eq : y=x
    · subst y
      simp only [List.map_cons,List.sum_cons,List.count_cons_self,List.length_cons,Nat.succ_mul]
      have diff := Nat.add_sub_of_le lo
      omega
    · simp only [List.map_cons,List.sum_cons,List.count_cons_of_ne eq,List.length_cons,Nat.succ_mul]
      omega

/-- The corresponding gain from a repeated upper endpoint. -/
theorem lower (f : Nat → Nat) (y L : Nat) (ys : List Nat) (high : L≤f y)
    (range : ∀ z∈ys, L≤f z) :
    ys.length*L+ys.count y*(f y-L)≤(ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons z zs ih =>
    have rest := ih (fun t ht => range t (List.mem_cons_of_mem z ht))
    have val := range z (by simp)
    by_cases eq : z=y
    · subst z
      simp only [List.map_cons,List.sum_cons,List.count_cons_self,List.length_cons,Nat.succ_mul]
      have diff := Nat.add_sub_of_le high
      omega
    · simp only [List.map_cons,List.sum_cons,List.count_cons_of_ne eq,List.length_cons,Nat.succ_mul]
      omega

/-- If the minimum and maximum occur on opposite sides of an equal-sum
equal-length relation, their multiplicities together do not exceed one
side length. The endpoint gap can be arbitrary and is cancelled exactly. -/
theorem opposite (f : Nat → Nat) (x y : Nat) (xs ys : List Nat)
    (lt : f x<f y) (above : ∀ a∈ys, f x≤f a) (below : ∀ a∈xs, f a≤f y)
    (sizes : xs.length=ys.length) (same : (xs.map f).sum=(ys.map f).sum) :
    xs.count x+ys.count y≤xs.length := by
  let H:=f y-f x
  have a := upper f x (f y) xs (Nat.le_of_lt lt) below
  have b := lower f y (f x) ys (Nat.le_of_lt lt) above
  change (xs.map f).sum+xs.count x*H≤xs.length*f y at a
  change ys.length*f x+ys.count y*H≤(ys.map f).sum at b
  have split : f y=f x+H := (Nat.add_sub_of_le (Nat.le_of_lt lt)).symm
  rw [←sizes,←same] at b
  rw [split,Nat.mul_add] at a
  have bound : (xs.count x+ys.count y)*H≤xs.length*H := by
    rw [Nat.add_mul]
    omega
  exact Nat.le_of_mul_le_mul_right bound (Nat.sub_pos_iff_lt.mpr lt)

/-- Distinct extrema on one side consume disjoint entries. -/
theorem together (xs : List Nat) (x y : Nat) (ne : x≠y) :
    xs.count x+xs.count y≤xs.length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    by_cases left : z=x
    · subst z
      simp only [List.count_cons_self,List.count_cons_of_ne ne,List.length_cons]
      omega
    · by_cases right : z=y
      · subst z
        simp only [List.count_cons_self,List.count_cons_of_ne left,List.length_cons]
        omega
      · simp only [List.count_cons_of_ne left,List.count_cons_of_ne right,List.length_cons]
        omega

end Erdos41.ExtremalCounts
#print axioms Erdos41.ExtremalCounts.opposite
#print axioms Erdos41.ExtremalCounts.together
