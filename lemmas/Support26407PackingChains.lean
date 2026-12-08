prelude
import Force8191Euler
import Support26407PackingDP
import Init.Data.List.Perm
import Init.Data.List.Nat.Sum

/-! The cost of a residual partition is bounded by the price certificate for its
disjoint nonzero anchor masks, plus the separate allowance for free entries. -/
namespace Support26407PackingChains

open Force8191Euler Support26407PackingDP

private theorem mass_append (cost : Nat → Nat) (xs ys : List Nat) :
    mass cost (xs ++ ys) = mass cost xs + mass cost ys := by
  simp only [mass, List.map_append, List.sum_append_nat]

private theorem mass_perm (cost : Nat → Nat) {xs ys : List Nat} (same : xs.Perm ys) :
    mass cost xs = mass cost ys :=
  (same.map cost).sum_nat

/-- Adding the actual costs of each chain adds its scaled allowance just once. -/
theorem labelled_mass_le (cost weight : Nat → Nat) (D : Nat)
    (labelled : List (Nat × List Nat))
    (caps : ∀ pair ∈ labelled, mass cost pair.2 ≤ weight pair.1 * D) :
    mass cost (labelled.flatMap Prod.snd) ≤ ((labelled.map Prod.fst).map weight).sum * D := by
  induction labelled with
  | nil => simp [mass]
  | cons x rest ih =>
    have first := caps x (List.mem_cons_self ..)
    have following := ih (fun pair hp => caps pair (List.mem_cons_of_mem _ hp))
    change mass cost (x.2 ++ rest.flatMap Prod.snd) ≤
      (weight x.1 + ((rest.map Prod.fst).map weight).sum) * D
    rw [mass_append, Nat.add_mul]
    exact Nat.add_le_add first following

/-- A permutation certificate accounts for every occurrence, including repeated
values. Each nonempty anchor mask can pay for at most one labelled chain. -/
theorem residual_mass_le {cost weight : Nat → Nat} {D full upper : Nat} {prices : List Nat}
    {outside free : List Nat} {labelled : List (Nat × List Nat)}
    (partition : outside.Perm (free ++ labelled.flatMap Prod.snd))
    (free_cap : mass cost free ≤ weight 0 * D)
    (chain_caps : ∀ pair ∈ labelled, mass cost pair.2 ≤ weight pair.1 * D)
    (contained : ∀ s ∈ labelled.map Prod.fst, s ≠ 0 ∧ s &&& full = s)
    (disjoint : (labelled.map Prod.fst).Pairwise (fun a b => a &&& b = 0))
    (checked : checkCharges full weight prices = true)
    (total : weight 0 + charges prices full ≤ upper) :
    mass cost outside ≤ upper * D := by
  have packed := packing_le_charges checked (Nat.le_refl full) (labelled.map Prod.fst) contained disjoint
  rw [mass_perm cost partition, mass_append]
  calc
    _ ≤ weight 0 * D + ((labelled.map Prod.fst).map weight).sum * D :=
      Nat.add_le_add free_cap (labelled_mass_le cost weight D labelled chain_caps)
    _ = (weight 0 + ((labelled.map Prod.fst).map weight).sum) * D := (Nat.add_mul ..).symm
    _ ≤ upper * D := Nat.mul_le_mul_right D (Nat.le_trans (Nat.add_le_add_left packed _) total)

#print axioms labelled_mass_le
#print axioms residual_mass_le
end Support26407PackingChains
