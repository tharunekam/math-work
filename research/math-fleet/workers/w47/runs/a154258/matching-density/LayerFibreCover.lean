module
prelude
public import LayerConductor
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Perm
public import Init.RCases

@[expose] public section
namespace FibonacciCover.LayerConductor

/-- The two residue classes that can hit a private index line at each layer.
    Their residues are allowed to depend on the private witness at that layer. -/
structure FibreRow where
  depth : Nat
  first : Nat → Nat
  second : Nat → Nat

private def progression (d r copies : Nat) : List Nat :=
  (List.range copies).map fun k => r + d * k

private def samples (q n j : Nat) (r : FibreRow) : List Nat :=
  if j < r.depth then
    let d := q ^ (r.depth - j)
    let copies := q ^ (n - r.depth + j)
    progression d (r.first j) copies ++ progression d (r.second j) copies
  else []

private theorem samples_length (q n j : Nat) (r : FibreRow) :
    (samples q n j r).length = weight q n j r.depth := by
  by_cases h : j < r.depth
  · simp [samples, weight, h, progression, Nat.two_mul]
  · simp [samples, weight, h]

private theorem union_length (q n j : Nat) (rows : List FibreRow) :
    (rows.flatMap (samples q n j)).length = mass q n j (rows.map FibreRow.depth) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, mass, samples_length, ih]

private theorem progression_mem {d r copies i : Nat} (pos : 0 < d) (bound : i < copies * d)
    (residue : i % d = r) : i ∈ progression d r copies := by
  apply List.mem_map.mpr
  refine ⟨i / d, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr bound), ?_⟩
  rw [← residue]
  exact Nat.mod_add_div i d

/-- A whole line is covered at every depth by at most two classes of each active
    local period. This statement starts with membership, not a cardinality inequality. -/
theorem weighted_depth_of_two_residues (q n : Nat) (rows : List FibreRow)
    (base : 1 < q) (positive : 0 < n) (bounded : ∀ r ∈ rows, r.depth ≤ n)
    (covers : ∀ j, j < n → ∀ i, i < q ^ n → ∃ r ∈ rows,
      j < r.depth ∧ (i % q ^ (r.depth - j) = r.first j ∨
                     i % q ^ (r.depth - j) = r.second j)) :
    (q - 1) * n + 1 ≤ 2 * rows.length := by
  have bounds : ∀ w ∈ rows.map FibreRow.depth, w ≤ n := by
    intro w hw
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp hw
    exact eq ▸ bounded r hr
  have occupancy (j : Nat) (hj : j < n) : q ^ n ≤ mass q n j (rows.map FibreRow.depth) := by
    have subset : List.range (q ^ n) ⊆ rows.flatMap (samples q n j) := by
      intro i hi
      have small := List.mem_range.mp hi
      obtain ⟨r, hr, active, eq⟩ := covers j hj i small
      have rwBound := bounded r hr
      have exponent : n - r.depth + j + (r.depth - j) = n := by omega
      have product : q ^ (n - r.depth + j) * q ^ (r.depth - j) = q ^ n := by
        rw [← Nat.pow_add, exponent]
      have size : i < q ^ (n - r.depth + j) * q ^ (r.depth - j) := product ▸ small
      have nonzero : 0 < q ^ (r.depth - j) := Nat.pow_pos (by omega)
      apply List.mem_flatMap.mpr
      refine ⟨r, hr, ?_⟩
      simp only [samples, if_pos active, List.mem_append]
      exact eq.elim (fun h => Or.inl (progression_mem nonzero size h))
                    (fun h => Or.inr (progression_mem nonzero size h))
    have card := List.nodup_range.length_le_of_subset subset
    simpa only [List.length_range, union_length] using card
  simpa only [List.length_map] using weighted_depth q n (rows.map FibreRow.depth) base positive bounds occupancy

#print axioms weighted_depth_of_two_residues
end FibonacciCover.LayerConductor
