import lemmas.SunBaseNineCoverBudget

/-! Index every coordinate modulus used by the finite CRT, including the
source of each moving path and its last processed successor. -/

namespace SunBaseNine.CoverBudget
open Budget
open PrimitiveSelector.Truncation

abbrev Index := ActiveRow × Nat

noncomputable def primeAt (z : Index) : Nat := (rowChain z.1).vertex z.2

noncomputable def entryModulus : Index → Nat
  | (r,0) => r.val.prime^2
  | (r,i+1) => (rowChain r).weight i

theorem entryModulus_power (z : Index) : ∃ a, entryModulus z = primeAt z ^ a := by
  rcases z with ⟨r, i⟩
  cases i with
  | zero => exact ⟨2, rfl⟩
  | succ i => exact ⟨2*level (chain_edge (rowSeed r) i)+2, rfl⟩

noncomputable def indices (E : Nat) : List Index :=
  activeRows.attach.flatMap (fun r =>
    (List.range (cutoff (rowChain r) E + 2)).map (fun i => (r,i)))

noncomputable def moduli (E : Nat) : List Nat :=
  SunChannel3125.M :: 121 :: (indices E).map entryModulus

private theorem row_product (r : ActiveRow) (n : Nat) :
    (((List.range (n+1)).map (fun i => (r,i))).map entryModulus).prod =
      r.val.prime^2 * edgeProduct (rowChain r).weight n := by
  induction n with
  | zero => simp [List.range_succ, entryModulus, edgeProduct]
  | succ n ih =>
    rw [List.range_succ (n := n+1), List.map_append, List.map_append, List.prod_append, ih]
    simp [entryModulus, edgeProduct, Nat.mul_assoc]

private theorem forest_product (rs : List ActiveRow) (E : Nat) :
    ((rs.flatMap (fun r =>
        (List.range (cutoff (rowChain r) E + 2)).map (fun i => (r,i)))).map entryModulus).prod =
      (rs.map (fun r => r.val.prime^2)).prod *
        (rs.map (fun r => chainModulus (rowChain r) E)).prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, row_product, ih]
    simp only [List.map_cons, List.prod_cons, chainModulus]
    ac_rfl

/-- The stationary prime is precisely 11, whose square is 121. -/
private theorem source_split :
    (SunBaseNineCover.rows.map (fun r => r.prime^2)).prod =
      121 * (activeRows.attach.map (fun r => r.val.prime^2)).prod := by decide

theorem moduli_product (E : Nat) : (moduli E).prod = coordinateModulus E := by
  simp only [moduli, indices, List.prod_cons, coordinateModulus, modulus, fixedModulus, forest,
    List.map_map]
  rw [forest_product, source_split]
  simp only [Nat.mul_assoc]
  rfl

#print axioms entryModulus_power
#print axioms moduli_product
end SunBaseNine.CoverBudget
