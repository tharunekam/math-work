module
prelude
public import HarmonicSignedRows
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Erase
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega

@[expose] public section
namespace Erdos41.HarmonicWeightPacking
open HarmonicSignedRows

/-- An injective collection of integer sites may use the whole weighted
budget of an ambient list, with arbitrary nonnegative integer weights. -/
theorem sum_le_of_nodup_subset (w : Nat → Nat) (sites ambient : List Nat)
    (nd : sites.Nodup) (cover : sites ⊆ ambient) :
    (sites.map w).sum ≤ (ambient.map w).sum := by
  induction sites generalizing ambient with
  | nil => simp
  | cons a tail ih =>
    rw [List.nodup_cons] at nd
    have present : a ∈ ambient := cover (show a ∈ a :: tail from List.mem_cons_self)
    have rest : tail ⊆ ambient.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => nd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (cover (List.mem_cons_of_mem _ hx))
    have bound := ih _ nd.2 rest
    have perm := (List.perm_cons_erase present).map w
    have total := perm.sum_nat
    simp only [List.map_cons, List.sum_cons] at total ⊢
    omega

/-- Every positive signed value can be charged once, even if the list mixes
all three orientations. The weight function can be any scaled integer
approximation to the clipped reciprocal used in the harmonic argument. -/
theorem positive_weight_budget (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List Row) (w : Nat → Nat) (B : Nat) (nd : rows.Nodup)
    (valid : ∀ r ∈ rows, r.valid P)
    (within : ∀ r ∈ rows, 0<r.value ∧ r.value ≤ B) :
    (rows.map (fun r => w r.value.toNat)).sum ≤ ((List.range (B+1)).map w).sum := by
  let code (r : Row) := r.value.toNat
  have distinct : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro r s hr hs ne he
    apply ne
    apply all_orientations_injective P uniq r s (valid _ hr) (valid _ hs)
    have pr := (within _ hr).1
    have ps := (within _ hs).1
    change r.value.toNat=s.value.toNat at he
    omega
  have covers : rows.map code ⊆ List.range (B+1) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have br := within _ hr
    apply List.mem_range.mpr
    change r.value.toNat < B+1
    omega
  simpa only [List.map_map, Function.comp_def, code] using
    sum_le_of_nodup_subset w (rows.map code) _ distinct covers

end Erdos41.HarmonicWeightPacking
#print axioms Erdos41.HarmonicWeightPacking.sum_le_of_nodup_subset
#print axioms Erdos41.HarmonicWeightPacking.positive_weight_budget
