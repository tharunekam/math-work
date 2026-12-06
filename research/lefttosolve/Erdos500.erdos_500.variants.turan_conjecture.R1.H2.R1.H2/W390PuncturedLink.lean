import W390SharpLink
import W390CleanFacts
import Mathlib.Combinatorics.SetFamily.Shatter

/-! A standard punctured link with a shattered set of size three. -/
namespace W390PuncturedLink

abbrev Vertex := Fin 9
abbrev Graph := Finset (Finset Vertex)

/-- The ninth vertex is a second preimage of the original pivot. -/
def collapse (v : Vertex) : W390SharpLink.Vertex :=
  ⟨v.val % 8, Nat.mod_lt _ (by decide)⟩

def witness : Graph := W390Clone.pull collapse W390SharpLink.witness

def columns : Finset Vertex := {6, 5, 3}

/-- Open neighborhoods in the link, with the pivot removed from its vertex set. -/
def linkFamily (G : Graph) (p : Vertex) : Graph :=
  ((Finset.univ : Finset Vertex).erase p).image fun r =>
    ((Finset.univ : Finset Vertex).erase p).filter fun x =>
      ({p, r, x} : Finset Vertex) ∈ G

theorem uniform : witness ⊆ (Finset.univ : Finset Vertex).powersetCard 3 :=
  W390Clone.pull_uniform collapse W390SharpLink.witness

theorem clean : W390Structure.Clean witness := by
  have original : W390Clone.CleanOn W390SharpLink.witness Finset.univ := by
    intro S _ hS
    change W390SharpLink.edgeCount W390SharpLink.witness S ≠ 1 ∧
      W390SharpLink.edgeCount W390SharpLink.witness S ≠ 4
    rcases W390SharpLink.clean_four S hS with h | h | h <;> omega
  have transferred := W390Clone.pull_clean collapse W390SharpLink.witness
    W390SharpLink.uniform Finset.univ (fun _ => Finset.mem_univ _) original
  exact (W390Clone.cleanOn_univ_iff witness uniform).mp transferred

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem witness_card : witness.card = 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The new vertex realizes the empty trace without being the pivot. -/
theorem new_vertex_empty :
    columns.filter (fun x => ({0, 8, x} : Finset Vertex) ∈ witness) = ∅ := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem nonpivot_traces :
    ((Finset.univ : Finset Vertex).erase 0).image
      (fun r => columns.filter (fun x => ({0, r, x} : Finset Vertex) ∈ witness)) =
        columns.powerset := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem shatters_columns : (linkFamily witness 0).Shatters columns :=
  Finset.shatters_iff.mpr (by decide +kernel)

theorem three_le_vcDim : 3 ≤ (linkFamily witness 0).vcDim := by
  have card_columns : columns.card = 3 := by decide +kernel
  simpa only [card_columns] using shatters_columns.card_le_vcDim

theorem family_card_le_eight : (linkFamily witness 0).card ≤ 8 := by
  unfold linkFamily
  calc
    _ ≤ ((Finset.univ : Finset Vertex).erase 0).card := Finset.card_image_le
    _ = 8 := by decide

private theorem vcDim_le_three_of_card_le_eight (F : Graph) (hF : F.card ≤ 8) :
    F.vcDim ≤ 3 := by
  change F.shatterer.sup Finset.card ≤ 3
  apply Finset.sup_le
  intro S hS
  have traced := Finset.shatters_iff.mp (Finset.mem_shatterer.mp hS)
  have bound : 2 ^ S.card ≤ 8 := by
    rw [← Finset.card_powerset, ← traced]
    exact Finset.card_image_le.trans hF
  by_contra hlarge
  have four : 4 ≤ S.card := by omega
  have positive : 0 < (2 : ℕ) ^ (S.card - 4) := pow_pos (by decide) _
  have decompose : S.card = (S.card - 4) + 4 := (Nat.sub_add_cancel four).symm
  rw [decompose, pow_add, show (2 : ℕ)^4 = 16 by decide] at bound
  omega

theorem vcDim_le_three : (linkFamily witness 0).vcDim ≤ 3 :=
  vcDim_le_three_of_card_le_eight _ family_card_le_eight

theorem vcDim_eq_three : (linkFamily witness 0).vcDim = 3 :=
  Nat.le_antisymm vcDim_le_three three_le_vcDim

/-- The link on the eight nonpivot vertices shatters three of its vertices. -/
theorem standard_link_lower_example :
    ∃ (G : Graph) (p : Vertex) (C : Finset Vertex),
      G ⊆ (Finset.univ : Finset Vertex).powersetCard 3 ∧
      G.card = 46 ∧ W390Structure.Clean G ∧
      C.card = 3 ∧ p ∉ C ∧ (linkFamily G p).Shatters C ∧
      (linkFamily G p).vcDim = 3 := by
  exact ⟨witness, 0, columns, uniform, witness_card, clean,
    by decide +kernel, by decide +kernel, shatters_columns, vcDim_eq_three⟩

end W390PuncturedLink
