import FleetHelpers.PredecessorGeometry
import FleetHelpers.PairClassificationTerminal
import FleetHelpers.FourteenReduction

namespace FleetHelpers.OrderThirteenAssembly

open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks FleetHelpers.VertexDeletion
open FleetHelpers.VertexLinks FleetHelpers.LinkCertificate FleetHelpers.PairClassificationCohort

abbrev Family (n : Nat) := Finset (Finset (Fin n))

/-- The roster entry is identified by its concrete lookup index and an actual
permutation of the registered finite vertex type. -/
def Occurs {n : Nat} (roster : List Nat) (H : Family n) : Prop :=
  ∃ (index mask : Nat) (π : Equiv.Perm (Fin n)),
    roster[index]? = some mask ∧ relabel π H = family n mask

def CoversLevel {n : Nat} (size : Nat) (roster : List Nat) : Prop :=
  ∀ H : Family n, H.IsUniform 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
    H.card = size → Occurs roster H

def Included (roster : List Nat) (rows : List Parent) : Prop :=
  ∀ (i b : Nat), roster[i]? = some b → b ∈ rows.map Parent.mask

def CoversParents (lowest : Nat) (rows : List Parent) : Prop :=
  ∀ H : Family 12, H.IsUniform 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
    lowest ≤ H.card → H.card ≤ 136 →
    ∃ b ∈ rows.map Parent.mask, ∃ π : Equiv.Perm (Fin 12), relabel π H = family 12 b

private theorem include_level {s : Nat} {roster : List Nat} {rows : List Parent}
    (cover : CoversLevel (n := 12) s roster) (inRows : Included roster rows)
    (H : Family 12) (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (size : H.card = s) :
    ∃ b ∈ rows.map Parent.mask, ∃ π : Equiv.Perm (Fin 12), relabel π H = family 12 b := by
  obtain ⟨i,b,π,found,same⟩ := cover H hu hf size
  exact ⟨b,inRows i b found,π,same⟩

/-- Only the 135- and 136-edge predecessor levels are needed to exclude 175. -/
theorem upper_parents {r135 r136 : List Nat} {rows : List Parent}
    (c135 : CoversLevel (n := 12) 135 r135) (i135 : Included r135 rows)
    (c136 : CoversLevel (n := 12) 136 r136) (i136 : Included r136 rows) :
    CoversParents 135 rows := by
  intro H hu hf lo hi
  by_cases sz : H.card = 135
  · exact include_level c135 i135 H hu hf sz
  · exact include_level c136 i136 H hu hf (by omega)

/-- Classifying 174 also requires the 134-edge predecessor level. -/
theorem classification_parents {r134 r135 r136 : List Nat} {rows : List Parent}
    (c134 : CoversLevel (n := 12) 134 r134) (i134 : Included r134 rows)
    (c135 : CoversLevel (n := 12) 135 r135) (i135 : Included r135 rows)
    (c136 : CoversLevel (n := 12) 136 r136) (i136 : Included r136 rows) :
    CoversParents 134 rows := by
  intro H hu hf lo hi
  by_cases sz : H.card = 134
  · exact include_level c134 i134 H hu hf sz
  · exact upper_parents c135 i135 c136 i136 H hu hf (by omega) hi

/-- Each listed link carries an explicit permutation of the extension and a
concrete lookup in the 13-vertex target roster. -/
def RegisteredPositives (rows : List Parent) (roster : List Nat) : Prop :=
  ∀ p ∈ rows, ∀ a ∈ p.listed, ∃ (idx b : Nat) (π : Equiv.Perm (Fin 13)),
    roster[idx]? = some b ∧ relabel π (extend (family 12 p.mask) (pairFamily 12 a)) = family 13 b

private theorem reduce {total lowest : Nat} {rows : List Parent} (parents : CoversParents lowest rows)
    (threshold : ∀ a : Nat, total*10 ≤ 13*a → lowest ≤ a)
    (basis : RegistrationBasis.Basis 12) (triplesDistinct : (tripleRows 12).Nodup)
    (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136)
    (H : Family 13) (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (size : H.card = total) :
    ∃ (v : Fin 13) (b : Nat), b ∈ rows.map Parent.mask ∧
      ∃ π : Equiv.Perm (Fin 12), relabel π (eraseVertex v H 3) = family 12 b ∧
        PredecessorGeometry.Admissible 12 b total 102 (edgeLink v H).card (pairMask (relabel π (edgeLink v H))) := by
  obtain ⟨v,maximal,average,_,_,_⟩ := CensusInduction.maximum_deletion_witness H hu hf
  have upper := (FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (eraseVertex_uniform v H)
    (eraseVertex_free v H hf)).trans cap12
  obtain ⟨b,hb,π,identified⟩ := parents _ (eraseVertex_uniform v H) (eraseVertex_free v H hf)
    (threshold _ (by simpa only [size] using average)) upper
  refine ⟨v,b,hb,π,identified,?_⟩
  simpa only [size] using PredecessorGeometry.admissible v π H hu hf maximal b identified basis triplesDistinct cap11

/-- The size-175 terminal packet and the two registered upper predecessor
levels suffice for the exact extremal number on thirteen vertices. -/
theorem exact_of_terminal {rows : List Parent} (parents : CoversParents 135 rows)
    (closed : AllClassified 12 175 102 rows) (empty : PairClassificationTerminal.AllEmpty rows)
    (basis : RegistrationBasis.Basis 12) (triplesDistinct : (tripleRows 12).Nodup)
    (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136) :
    Hypergraph.cliqueExtremalNumber 13 3 4 = 174 := by
  refine le_antisymm (CensusInduction.upper_of_excluded_size (by decide) ?_) FourteenReduction.cyclic_lower.1
  intro H hu hf sz
  obtain ⟨v,b,hb,π,_,w⟩ := reduce (total := 175) parents (by intro a h; omega)
    basis triplesDistinct cap11 cap12 H hu hf sz
  exact PairClassificationTerminal.refute closed empty b hb (pairMask (relabel π (edgeLink v H)))
    (edgeLink v H).card w.sum w.count w.legal w.single w.pairwise

/-- The complete size-174 positive packet, together with the extension
isomorphisms, identifies every labelled extremal family in the supplied roster. -/
theorem cover_of_listed {rows : List Parent} {targets : List Nat} (parents : CoversParents 134 rows)
    (closed : AllClassified 12 174 102 rows) (maps : RegisteredPositives rows targets)
    (basis : RegistrationBasis.Basis 12) (triplesDistinct : (tripleRows 12).Nodup)
    (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136) : CoversLevel (n := 13) 174 targets := by
  intro H hu hf sz
  obtain ⟨v,b,hb,π,identified,w⟩ := reduce (total := 174) parents (by intro a h; omega)
    basis triplesDistinct cap11 cap12 H hu hf sz
  obtain ⟨p,hp,base,a,ha,same⟩ := of_mask closed b hb (pairMask (relabel π (edgeLink v H)))
    (edgeLink v H).card w.sum w.count w.legal w.single w.pairwise
  obtain ⟨idx,target,e,lookup,map⟩ := maps p hp a ha
  rw [base] at map
  obtain ⟨σ,answer⟩ := PredecessorGeometry.lift_registered_link basis H hu v π identified same e map
  exact ⟨idx,target,σ,lookup,answer⟩

#print axioms exact_of_terminal
#print axioms cover_of_listed
end FleetHelpers.OrderThirteenAssembly
