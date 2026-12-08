import lemmas.SunBaseNineCoverModuli
import lemmas.SunBaseNineFixed

/-! Pairwise coprimality for the actual finite list of coordinate moduli. -/
namespace SunBaseNine.CoverBudget

open Budget SunBaseNineForest SunBaseNineFixed

private theorem range_unique (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ_eq_map]
    apply List.pairwise_cons.mpr
    constructor
    · intro y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      omega
    · apply List.pairwise_map.mpr
      exact ih.imp (fun h eq => h (Nat.succ.inj eq))

private theorem distinct_active : activeRows.attach.Nodup := by decide

/-- Each active row contributes every depth from zero through its final
processed successor, and no row-depth index occurs twice. -/
theorem indices_nodup (E : Nat) : (indices E).Nodup := by
  unfold indices
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    apply List.pairwise_map.mpr
    exact (range_unique _).imp (fun h eq => h (congrArg Prod.snd eq))
  · apply distinct_active.imp
    intro r s distinct x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact distinct (congrArg Prod.fst eq)

private theorem source_ne_eleven (r : ActiveRow) : r.val.prime ≠ 11 := by
  have h := (List.mem_filter.mp r.property).2
  simpa using h

theorem entry_coprime_fixed (z : Index) : Nat.Coprime SunChannel3125.M (entryModulus z) := by
  obtain ⟨a,eq⟩ := entryModulus_power z
  rw [eq]
  exact (vertex_coprime_fixed z.1.val (listed z.1) z.2).symm.pow_right a

theorem entry_coprime_121 (z : Index) : Nat.Coprime 121 (entryModulus z) := by
  obtain ⟨a,eq⟩ := entryModulus_power z
  rw [eq]
  exact (vertex_coprime_121 z.1.val (listed z.1) (source_ne_eleven z.1) z.2).symm.pow_right a

theorem entries_coprime {x y : Index} (different : x ≠ y) :
    (entryModulus x).Coprime (entryModulus y) := by
  obtain ⟨a,hx⟩ := entryModulus_power x
  obtain ⟨b,hy⟩ := entryModulus_power y
  rw [hx,hy]
  apply coprime_powers x.1.val y.1.val (listed x.1) (listed y.1) x.2 y.2 a b
  intro e
  apply different
  have row : x.1.val = y.1.val := congrArg (fun z : SunBaseNineCover.Row × Nat => z.1) e
  have depth : x.2 = y.2 := congrArg (fun z : SunBaseNineCover.Row × Nat => z.2) e
  exact Prod.ext (Subtype.ext row) depth

theorem entry_positive (z : Index) : 0 < entryModulus z := by
  obtain ⟨a,eq⟩ := entryModulus_power z
  rw [eq]
  exact Nat.pow_pos (Nat.zero_lt_of_lt (vertex_prime z.1.val (listed z.1) z.2).1)

theorem moduli_positive (E : Nat) : ∀ m ∈ moduli E, 0 < m := by
  intro m hm
  rcases List.mem_cons.mp hm with fixed | tail
  · subst m
    decide
  · rcases List.mem_cons.mp tail with stationary | moving
    · subst m
      decide
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp moving
      exact entry_positive z

/-- All local congruences in the coordinate-modulus budget can be imposed
simultaneously by the Chinese remainder theorem. -/
theorem moduli_pairwise (E : Nat) : (moduli E).Pairwise Nat.Coprime := by
  have moves : ((indices E).map entryModulus).Pairwise Nat.Coprime :=
    List.pairwise_map.mpr ((indices_nodup E).imp (fun h => entries_coprime h))
  unfold moduli
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with h | hm
    · subst x
      exact fixed_coprime_121
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
      exact entry_coprime_fixed z
  · apply List.pairwise_cons.mpr
    refine ⟨?_,moves⟩
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact entry_coprime_121 z

#print axioms indices_nodup
#print axioms entry_coprime_fixed
#print axioms entry_coprime_121
#print axioms entries_coprime
#print axioms moduli_positive
#print axioms moduli_pairwise

end SunBaseNine.CoverBudget
