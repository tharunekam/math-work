prelude
import Support26407ForestGeometry
import Support26407PackingCosts

/-! Unrounded bounds for the physical anchor-free chains. Distinct physical
leaves cannot occupy the same exponent cell since their successors differ. -/
namespace Support26407FreePhysical

open Force8191Euler Support26407PackingMass Support26407PackingCosts
open Support26407ChainGeometry Support26407ForestPhysical Support26407ForestGeometry
open Erdos1052.SupportContinuationMass

private theorem charge_halves {outside : List Nat} {q : Nat} {later : List Nat}
    (hq : 1 < q) (inside : q :: later ⊆ outside) (steps : SupplierSteps q later) :
    Halves (cost outside q) (later.map (cost outside)) := by
  induction later generalizing q with
  | nil => trivial
  | cons p tail ih =>
    obtain ⟨⟨k, hk, eq⟩, rest⟩ := steps
    have grow : 2*(q-1) ≤ p-1 :=
      Nat.le_trans (Nat.mul_le_mul_right _ hk) (supplier_growth hq hk eq)
    have inner : p :: tail ⊆ outside := fun _ hx => inside (List.mem_cons_of_mem _ hx)
    exact ⟨cost_halves (Nat.sub_pos_of_lt hq) grow
      (exact_cost outside (inside (List.mem_cons_self ..)))
      (exact_cost outside (inner (List.mem_cons_self ..))), ih (by omega) inner rest⟩

/-- No per-chain rounding is incurred before a grid of distinct roots is summed. -/
theorem unrounded {outside : List Nat} {q : Nat} {later : List Nat} (hq : 2 < q)
    (inside : q :: later ⊆ outside) (steps : SupplierSteps q later) :
    (q+1) * mass (cost outside) (q :: later) ≤ 4*L*denominator outside := by
  have m : mass (cost outside) (q :: later) ≤ 2*cost outside q :=
    chain_mass _ _ (charge_halves (by omega) inside steps)
  have ratio : q+1 ≤ 2*(q-1) := by omega
  calc
    _ ≤ (2*(q-1))*(2*cost outside q) := Nat.mul_le_mul ratio m
    _ = (2*2)*((q-1)*cost outside q) := by ac_rfl
    _ = _ := by
      rw [exact_cost outside (inside (List.mem_cons_self ..))]
      exact (Nat.mul_assoc 4 L _).symm

/-- Equal exponent pairs give equal successors, and hence equal leaves.
No unique factorization or injectivity hypothesis on the chosen labels is required. -/
theorem exponent_pairs_nodup (roots : List Nat) (distinct : roots.Nodup) (coords : Nat → Nat × Nat)
    (rep : ∀ q ∈ roots, q+1 = 2^(coords q).1 * 41^(coords q).2) :
    (roots.map coords).Nodup := by
  apply List.pairwise_map.mpr
  apply distinct.imp_of_mem
  intro p r hp hr ne eq
  apply ne
  have same : p+1 = r+1 := by rw [rep p hp, rep r hr, eq]
  omega

/-- Choose a pair for each occurring root, preserving any available description
of the cell, for example membership in one of the two exterior regions. -/
theorem choose_coordinates (roots : List Nat) (allowed : Nat → Nat → Nat → Prop)
    (factor : ∀ q ∈ roots, ∃ a b : Nat, q+1 = 2^a * 41^b ∧ allowed q a b) :
    ∃ coords : Nat → Nat × Nat, ∀ q ∈ roots,
      q+1 = 2^(coords q).1 * 41^(coords q).2 ∧ allowed q (coords q).1 (coords q).2 := by
  classical
  have witness (q : Nat) (hq : q ∈ roots) : ∃ ab : Nat × Nat,
      q+1 = 2^ab.1 * 41^ab.2 ∧ allowed q ab.1 ab.2 := by
    obtain ⟨a, b, eq, bound⟩ := factor q hq
    exact ⟨(a,b), eq, bound⟩
  let coords (q : Nat) : Nat × Nat := if hq : q ∈ roots then (witness q hq).choose else (0,0)
  refine ⟨coords, ?_⟩
  intro q hq
  simpa only [coords, dif_pos hq] using (witness q hq).choose_spec

private theorem flatten_subfamily {group all : List (List Nat)} (sub : group.Sublist all) :
    group.flatten.Sublist all.flatten := by
  induction sub with
  | slnil => exact .slnil
  | cons c _ ih => exact ih.trans (List.sublist_append_right c _)
  | cons_cons c _ ih => exact (List.Sublist.refl c).append ih

private theorem map_heads (group : List (List Nat)) (nonempty : ∀ c ∈ group, c ≠ []) :
    group.map (fun c => c.headD 0) = heads group := by
  induction group with
  | nil => rfl
  | cons c rest ih =>
    have tail := ih (fun d hd => nonempty d (List.mem_cons_of_mem _ hd))
    cases c with
    | nil => exact False.elim (nonempty [] (List.mem_cons_self ..) rfl)
    | cons q later => exact congrArg (List.cons q) tail

/-- The weight sum used by the grid is exactly the charge of the flattened
physical family, including every vertex in every chain. -/
theorem mass_flatten (charge : Nat → Nat) (group : List (List Nat)) :
    (group.map (mass charge)).sum = mass charge group.flatten := by
  induction group with
  | nil => rfl
  | cons c rest ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, ih,
      mass, List.map_append, List.sum_append_nat]

/-- Supply the distinct grid labels and the unrounded cell inequality for any
subfamily of the physical free chains. The assigned exponents need only
represent the successors of the leaves that actually occur. -/
theorem subfamily_cells {outside anchors : List Nat} {free : List (List Nat)}
    {paid : List (Nat × List Nat)} (physical : PhysicalChains outside anchors free paid)
    (distinct : outside.Nodup) (large : ∀ p ∈ outside, 2 < p)
    (group : List (List Nat)) (included : group.Sublist free) (coords : Nat → Nat × Nat)
    (rep : ∀ q ∈ heads group, q+1 = 2^(coords q).1 * 41^(coords q).2) :
    (group.map (fun c => coords (c.headD 0))).Nodup ∧
    ∀ c ∈ group, (2^(coords (c.headD 0)).1 * 41^(coords (c.headD 0)).2) *
      mass (cost outside) c ≤ 4*L*denominator outside := by
  have fullND : (free.flatten ++ paid.flatMap Prod.snd).Nodup := physical.cover.nodup_iff.mp distinct
  have freeND : free.flatten.Nodup := (List.pairwise_append.mp fullND).1
  have groupND : group.flatten.Nodup := (flatten_subfamily included).nodup freeND
  have headND : (heads group).Nodup := (heads_sublist group).nodup groupND
  have nonempty (c : List Nat) (hc : c ∈ group) : c ≠ [] := by
    obtain ⟨q, later, rfl, _, _, _⟩ := physical.freePaths c (included.subset hc)
    simp
  have eq := map_heads group nonempty
  constructor
  · have result := exponent_pairs_nodup _ headND coords rep
    rw [← eq] at result
    simpa only [List.map_map, Function.comp_def] using result
  · intro c hc
    have hf := included.subset hc
    obtain ⟨q, later, rfl, _, _, steps⟩ := free_supplier physical hf
    have inside : q :: later ⊆ outside := fun t ht =>
      physical.cover.mem_iff.mpr (List.mem_append_left _
        (List.mem_flatten.mpr ⟨q :: later, hf, ht⟩))
    have root : q ∈ heads group := by
      rw [← eq]
      exact List.mem_map.mpr ⟨q :: later, hc, rfl⟩
    have bound := unrounded (large q (inside (List.mem_cons_self ..))) inside steps
    rw [rep q root] at bound
    exact bound

#print axioms unrounded
#print axioms exponent_pairs_nodup
#print axioms choose_coordinates
#print axioms mass_flatten
#print axioms subfamily_cells
end Support26407FreePhysical
