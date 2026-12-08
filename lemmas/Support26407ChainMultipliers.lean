prelude
import Init

/-! The finite multiplier list used on a small supplier edge. -/
namespace Support26407ChainMultipliers

def products : List Nat → List Nat
  | [] => [1]
  | q :: qs => products qs ++ (products qs).map (q * ·)

/-- Every product of a chosen sublist is enumerated, including the empty
product. Its witnesses need no uniqueness or primality assumptions. -/
theorem sublist_product {xs anchors : List Nat} (sub : xs.Sublist anchors) :
    xs.prod ∈ products anchors := by
  induction sub with
  | slnil => simp [products]
  | cons q _ ih => exact List.mem_append_left _ ih
  | cons_cons q _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def enumerate (anchors : List Nat) (A B M : Nat) : List Nat :=
  ((products anchors).flatMap fun t =>
    (List.range A).flatMap fun i =>
      (List.range B).map fun j => 2^(i+1)*41^j*t).filter (fun k => decide (k ≤ M))

/-- A physical multiplier with the stated squarefree anchor subproduct
lies in the finite table. The cutoff forces both exponent bounds. -/
theorem listed {anchors xs : List Nat} {A B M a b k : Nat}
    (sub : xs.Sublist anchors) (positive : ∀ q ∈ xs, 0 < q)
    (nonzero : 0 < a) (form : k = 2^a * 41^b * xs.prod) (small : k ≤ M)
    (low : M < 2^(A+1)) (high : M < 41^B) : k ∈ enumerate anchors A B M := by
  have productPos := List.prod_pos_iff_forall_pos_nat.mpr positive
  have twoPos : 0 < 2^a := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have fortyPos : 0 < 41^b := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have baseLe : 2^a * 41^b ≤ k := form ▸ Nat.le_mul_of_pos_right _ productPos
  have twoLe := Nat.le_trans (Nat.le_mul_of_pos_right (2^a) fortyPos) baseLe
  have fortyLe := Nat.le_trans (Nat.le_mul_of_pos_left (41^b) twoPos) baseLe
  have boundA : a ≤ A := by
    apply Nat.le_of_not_lt
    intro h
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have boundB : b < B := by
    apply Nat.lt_of_not_ge
    intro h
    have power := Nat.pow_le_pow_right (by decide : 0 < 41) h
    omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨xs.prod, sublist_product sub, ?_⟩, decide_eq_true small⟩
  refine List.mem_flatMap.mpr ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨b, List.mem_range.mpr boundB, ?_⟩
  have eq : a-1+1 = a := by omega
  simpa only [eq] using form.symm

/-- The actual 52 by 10 box in the 26407 row calculation covers all
eligible exponents through the published multiplier cutoff. -/
theorem listed_26407 {anchors xs : List Nat} {M a b k : Nat}
    (sub : xs.Sublist anchors) (positive : ∀ q ∈ xs, 0 < q)
    (nonzero : 0 < a) (form : k = 2^a * 41^b * xs.prod) (small : k ≤ M)
    (bound : M ≤ 250000) : k ∈ enumerate anchors 52 10 M :=
  listed sub positive nonzero form small
    (Nat.lt_of_le_of_lt bound (by decide +kernel))
    (Nat.lt_of_le_of_lt bound (by decide +kernel))

#print axioms listed_26407
end Support26407ChainMultipliers
