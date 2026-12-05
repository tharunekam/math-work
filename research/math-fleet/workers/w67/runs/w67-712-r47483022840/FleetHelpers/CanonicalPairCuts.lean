import FleetHelpers.PairDeletionCuts
import FleetHelpers.CanonicalDegreeCuts

namespace FleetHelpers.CanonicalPairCuts
open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion
open FleetHelpers.PairDeletionCuts FleetHelpers.IncidenceDegree FleetHelpers.DegreeCertificate
open FleetHelpers.CanonicalDegreeCuts FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.LinkGeometry FleetHelpers.LinkCertificate

/-- Count each edge incident to either endpoint once, including edges incident to both. -/
def touching {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (i j : α) : ℕ :=
  (H.filter fun e => i ∈ e ∨ j ∈ e).card

private theorem touching_add_joint {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (i j : α) :
    touching H i j + jointDegree H i j = degree H i + degree H j := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [touching,jointDegree,degree]
  | @insert e H he ih =>
    by_cases hi : i ∈ e <;> by_cases hj : j ∈ e <;>
      simp [touching,jointDegree,degree,Finset.filter_insert,he,hi,hj] at ih ⊢ <;> omega

theorem touching_cut {n : ℕ} (v : Fin ((n+1)+1)) (i j : Fin (n+1)) (hne : i ≠ j)
    (H : Finset (Finset (Fin ((n+1)+1)))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 +
      touching (eraseVertex v H 3) i j + touching (edgeLink v H) i j := by
  have cut := pair_degree_cut v i j hne H hu hf
  have old := touching_add_joint (eraseVertex v H 3) i j
  have link := touching_add_joint (edgeLink v H) i j
  rw [joint_of_pairs _ (link_uniform v H) i j hne] at link
  omega

private theorem touching_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (π : α ≃ β) (H : Finset (Finset α)) (i j : α) :
    touching (relabel π H) (π i) (π j) = touching H i j := by
  have mem (a : Finset α) (x : α) : π x ∈ a.image π ↔ x ∈ a := by
    constructor
    · intro h
      obtain ⟨z,hz,eq⟩ := mem_image.mp h
      exact π.injective eq ▸ hz
    · intro h
      exact mem_image.mpr ⟨x,h,rfl⟩
  have sub : (relabel π H).filter (fun a => π i ∈ a ∨ π j ∈ a) =
      relabel π (H.filter (fun a => i ∈ a ∨ j ∈ a)) := by
    ext e
    constructor
    · rintro he
      obtain ⟨hH,hx⟩ := mem_filter.mp he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hH
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hx.imp (mem _ _).mp (mem _ _).mp⟩,rfl⟩
    · rintro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨ha,hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,hx.imp (mem _ _).mpr (mem _ _).mpr⟩
  unfold touching
  rw [sub,relabel_card]

/-- degreeCount tests membership of each dictionary index. Repeated indices in
this append are therefore counted just once. -/
def starUnion (rows : List (List Nat)) (i j : Nat) : List Nat := IncidenceDegree.star rows i ++ IncidenceDegree.star rows j

private theorem active (n : Nat) (dict : List (List Nat)) (u : Fin n) (i : Nat) :
    u ∈ ((dict.map (asEdge n))[i]?.getD ∅) ↔ i ∈ IncidenceDegree.star dict u.val := by
  by_cases hi : i < dict.length
  · simp [hi,asEdge,IncidenceDegree.star]
  · simp [hi,IncidenceDegree.star]

theorem touching_decoded (n : Nat) (dict : List (List Nat))
    (hn : (dict.map (asEdge n)).Nodup) (mask : Nat) (u w : Fin n) :
    touching (selected ∅ (dict.map (asEdge n)) mask) u w =
      degreeCount dict.length mask (starUnion dict u.val w.val) := by
  unfold touching
  rw [filtered_selected_card _ _ hn]
  simp only [List.length_map,active,degreeCount_eq_present,starUnion,List.mem_append]

/-- An actual completion satisfies an ordinary input DegreeCut on each union
of two stars, computed entirely from the canonical old and link masks. -/
theorem canonical_pair_minimum {n : Nat} (v : Fin ((n+1)+1)) (π : Equiv.Perm (Fin (n+1)))
    (H : Finset (Finset (Fin ((n+1)+1)))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (base : Nat)
    (identified : relabel π (eraseVertex v H 3) = family (n+1) base)
    (triDistinct : (tripleRows (n+1)).Nodup) (pairDistinct : (pairRows (n+1)).Nodup)
    (pairTable : (pairRows (n+1)).toFinset = (univ : Finset (Fin (n+1))).powersetCard 2)
    (u w : Fin (n+1)) (distinct : u ≠ w) :
    H.card - Hypergraph.cliqueExtremalNumber n 3 4 -
       degreeCount (triples (n+1)).length base (starUnion (triples (n+1)) u.val w.val) ≤
      degreeCount (pairs (n+1)).length (pairMask (relabel π (edgeLink v H)))
        (starUnion (pairs (n+1)) u.val w.val) := by
  have hne : π.symm u ≠ π.symm w := fun e => distinct (π.symm.injective e)
  have bound := touching_cut v (π.symm u) (π.symm w) hne H hu hf
  have old : touching (family (n+1) base) u w =
      touching (eraseVertex v H 3) (π.symm u) (π.symm w) := by
    rw [← identified]
    simpa using touching_relabel π (eraseVertex v H 3) (π.symm u) (π.symm w)
  let P := relabel π (edgeLink v H)
  have link : touching P u w = touching (edgeLink v H) (π.symm u) (π.symm w) := by
    simpa [P] using touching_relabel π (edgeLink v H) (π.symm u) (π.symm w)
  have sub : P ⊆ (pairRows (n+1)).toFinset := by
    rw [pairTable]
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _, (relabel_uniform π _ _ (link_uniform v H)) e he⟩
  have same : pairFamily (n+1) (pairMask P) = P := selected_encode ∅ _ P sub
  have lc := touching_decoded (n+1) (pairs (n+1)) pairDistinct (pairMask P) u w
  change touching (pairFamily (n+1) (pairMask P)) u w = _ at lc
  rw [same] at lc
  have oc := touching_decoded (n+1) (triples (n+1)) triDistinct base u w
  change touching (family (n+1) base) u w = _ at oc
  rw [← old,← link,oc,lc] at bound
  change _ ≤ degreeCount _ (pairMask P) _
  omega

#print axioms canonical_pair_minimum
end FleetHelpers.CanonicalPairCuts
