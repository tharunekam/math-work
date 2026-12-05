module
prelude
public import Init

@[expose] public section
namespace Erdos41.WeightedTripleEnergy

def squares (xs : List Nat) : Nat := (xs.map (fun x => x*x)).sum

private theorem two_mul_le (x y : Nat) : 2*(x*y)≤x*x+y*y := by
  by_cases h : x≤y
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
    rw [Nat.mul_comm d x]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
    rw [Nat.mul_comm d y]
    omega

private theorem mixed (a : Nat) (xs : List Nat) :
    2*(a*xs.sum)≤xs.length*(a*a)+squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have one := two_mul_le a x
    simp only [List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul,squares,
      List.map_cons] at ih ⊢
    omega

theorem cauchy (xs : List Nat) : xs.sum*xs.sum≤xs.length*squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons a xs ih =>
    have middle := mixed a xs
    simp only [List.sum_cons,List.length_cons,squares,List.map_cons,Nat.succ_mul,
      Nat.add_mul,Nat.mul_add] at ih middle ⊢
    rw [Nat.mul_comm xs.sum a]
    omega

/-- All ordered products of one weight from either input. -/
def products (xs ys : List Nat) : List Nat :=
  xs.flatMap (fun a => ys.map (fun b => a*b))

private theorem squares_append (xs ys : List Nat) :
    squares (xs++ys)=squares xs+squares ys := by simp [squares]

private theorem squares_scale (a : Nat) (ys : List Nat) :
    squares (ys.map (fun b => a*b))=(a*a)*squares ys := by
  induction ys with
  | nil => simp [squares]
  | cons b ys ih =>
    simp only [List.map_cons,squares,List.sum_cons] at ih ⊢
    rw [ih,Nat.mul_add]
    ac_rfl

theorem product_squares (xs ys : List Nat) :
    squares (products xs ys)=squares xs*squares ys := by
  induction xs with
  | nil => simp [products,squares]
  | cons a xs ih =>
    change squares ((ys.map (fun b => a*b))++products xs ys)=_
    rw [squares_append,squares_scale,ih]
    simp only [squares,List.map_cons,List.sum_cons,Nat.add_mul]

private theorem partition_bound (buckets : List (List Nat)) (L : Nat)
    (cap : ∀ b∈buckets, b.length≤L) :
    (buckets.map (fun b => b.sum*b.sum)).sum≤L*squares buckets.flatten := by
  induction buckets with
  | nil => simp [squares]
  | cons b bs ih =>
    have first := Nat.le_trans (cauchy b) (Nat.mul_le_mul_right _ (cap b (by simp)))
    have rest := ih (fun x hx => cap x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,squares_append,Nat.mul_add]
    exact Nat.add_le_add first rest

/-- Any grouping of the ordered triple-product weights into fibers of at
most L members has quadratic energy bounded by L times the cubed single
square mass. Fibers need no ordering, and repeated weights are allowed. -/
theorem weighted_triple_energy (weights : List Nat) (buckets : List (List Nat)) (L : Nat)
    (partition : buckets.flatten.Perm (products weights (products weights weights)))
    (cap : ∀ b∈buckets, b.length≤L) :
    (buckets.map (fun b => b.sum*b.sum)).sum≤L*(squares weights)^3 := by
  have eq : squares buckets.flatten=squares (products weights (products weights weights)) :=
    (partition.map _).sum_nat
  rw [product_squares,product_squares] at eq
  have count := partition_bound buckets L cap
  rw [eq] at count
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using count

end Erdos41.WeightedTripleEnergy
#print axioms Erdos41.WeightedTripleEnergy.cauchy
#print axioms Erdos41.WeightedTripleEnergy.weighted_triple_energy
