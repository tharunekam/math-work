import FleetHelpers.RegisteredLinkDefs
import FleetHelpers.VertexLinks

namespace FleetHelpers.StageExtension

open FleetHelpers.LinkCases FleetHelpers.LinkGeometry FleetHelpers.LinkCertificate
open FleetHelpers.DualCertificate FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

/-- These are the finite facts needed to interpret a stage's blocking model.
The geometric meaning of the relabelings is supplied separately by `Registered`. -/
def Aligned (s : Stage) : Prop :=
  s.model.size = (pairs s.vertices).length ∧ s.model.budget + s.need = s.model.size ∧
  s.model.clauses = triangleClauses s.vertices s.base ∧
  s.model.listed = s.maps.map Relabel.link ∧
  ∀ a ∈ s.maps, (present s.model.size a.link).length = s.need

instance (s : Stage) : Decidable (Aligned s) := by
  unfold Aligned
  infer_instance

theorem aligned_of_consistent {s : Stage} (h : Consistent s) : Aligned s := by
  obtain ⟨a,b,c,e,f⟩ := h
  exact ⟨a,b,c,e,fun x hx => (f x hx).1⟩

private theorem listed_link (s : Stage) (aligned : Aligned s)
    (reject : ∀ x, Holds s.model.input x → False) (m : Nat)
    (count : (present (pairs s.vertices).length m).length = s.need)
    (legal : Legal s.vertices s.base m) :
    ∃ a ∈ s.maps, present (pairs s.vertices).length a.link =
      present (pairs s.vertices).length m := by
  obtain ⟨size,budget,clauses,listed,info⟩ := aligned
  have cnt : (present s.model.size m).length = s.need := by
    rw [size]; exact count
  obtain ⟨z,hz,eqz⟩ := forced_link s.model m reject
    (by rw [cnt,budget])
    (by
      intro a ha
      rw [listed] at ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact (info r hr).trans cnt.symm)
    (by rw [clauses,size]; exact legal)
  rw [listed] at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  rw [size] at eqz
  exact ⟨a,ha,eqz⟩

private theorem pair_at_mem {n : Nat} (P : Finset (Finset (Fin n))) (i : Nat)
    (hi : i < (pairRows n).length) :
    (pairMask P).testBit i = decide (pairAt n i ∈ P) := by
  unfold pairMask
  rw [encode_at _ _ i hi]
  simp [pairAt,hi]

private theorem safe_legal (s : Stage) (registered : Registered s) (P : Finset (Finset (Fin s.vertices)))
    (safe : ∀ E ∈ family s.vertices s.base, ¬ E.powersetCard 2 ⊆ P) :
    Legal s.vertices s.base (pairMask P) := by
  intro q hq
  obtain ⟨_,_,table,_⟩ := registered
  obtain ⟨edge,pairs_eq⟩ := table q hq
  have hn := safe _ edge
  obtain ⟨e,he,hp⟩ : ∃ e ∈ (corner s.vertices q).powersetCard 2, e ∉ P := by
    apply Classical.byContradiction
    intro h
    apply hn
    intro e he
    apply Classical.byContradiction
    intro hp
    exact h ⟨e,he,hp⟩
  obtain ⟨i,hi,bound,equal⟩ := pairs_eq e he
  exact ⟨i,hi,by simpa [pairRows] using bound,
    by rw [pair_at_mem P i bound,equal]; simp [hp]⟩

/-- Every canonical old three-family with an arbitrary uniform legal link of
the required size has an explicitly identified next representative. -/
private theorem canonical (s : Stage) (registered : Registered s) (aligned : Aligned s)
    (reject : ∀ x, Holds s.model.input x → False) (P : Finset (Finset (Fin s.vertices)))
    (uniform : P.IsUniform 2) (card : P.card = s.need)
    (safe : ∀ E ∈ family s.vertices s.base, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ s.maps, ∃ π : Equiv.Perm (Fin (s.vertices+1)),
      relabel π (extend (family s.vertices s.base) P) =
        family (s.vertices+1) r.target := by
  have legal := safe_legal s registered P safe
  obtain ⟨distinct,table,_,maps⟩ := registered
  have subset : P ⊆ (pairRows s.vertices).toFinset := by
    intro e he
    rw [table]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,uniform e he⟩
  have cnt := (encoded_card ∅ _ P subset distinct).trans card
  have size : (present (pairs s.vertices).length (pairMask P)).length =
      s.need := by simpa only [pairRows,List.length_map,pairMask] using cnt
  obtain ⟨r,hr,eqr⟩ := listed_link s aligned reject (pairMask P) size legal
  have peq : pairFamily s.vertices r.link = P := by
    have same : pairFamily s.vertices r.link =
        pairFamily s.vertices (pairMask P) := by
      unfold pairFamily selected
      simp only [pairRows, List.length_map]
      rw [eqr]
    exact same.trans (selected_encode ∅ _ P subset)
  obtain ⟨bij,result⟩ := maps r hr
  refine ⟨r,hr,Equiv.ofBijective _ bij,?_⟩
  rw [← peq]
  exact result

/-- A different distinguished vertex, or a different labelling of its deletion,
can be absorbed into the output permutation. -/
private theorem labelled (s : Stage) (registered : Registered s) (aligned : Aligned s)
    (reject : ∀ x, Holds s.model.input x → False) (v : Fin (s.vertices+1))
    (A P : Finset (Finset (Fin s.vertices))) (π : Equiv.Perm (Fin s.vertices))
    (base : relabel π A = family s.vertices s.base)
    (uniform : P.IsUniform 2) (card : P.card = s.need)
    (safe : ∀ E ∈ A, ¬ E.powersetCard 2 ⊆ P) :
    ∃ r ∈ s.maps, ∃ σ : Equiv.Perm (Fin (s.vertices+1)),
      relabel σ (extendAt v A P) = family (s.vertices+1) r.target := by
  have hf := relabel_safe π A P safe
  rw [base] at hf
  obtain ⟨r,hr,e,he⟩ := canonical s registered aligned reject (relabel π P)
    (relabel_uniform π _ _ uniform) ((relabel_card π _).trans card) hf
  refine ⟨r,hr,(place v π).trans e,?_⟩
  change relabel (e ∘ (place v π)) (extendAt v A P) = _
  rw [← relabel_comp, place_extend, base, he]

/-- Transfer the certified link classification to an actual registered family
with an arbitrary distinguished vertex and deletion isomorphism. -/
theorem classify_family (s : Stage) (aligned : Aligned s) (registered : Registered s)
    (reject : ∀ x, Holds s.model.input x → False) (H : Finset (Finset (Fin (s.vertices+1))))
    (v : Fin (s.vertices+1)) (π : Equiv.Perm (Fin s.vertices))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (base : relabel π (eraseVertex v H 3) = family s.vertices s.base)
    (card : (edgeLink v H).card = s.need) :
    ∃ r ∈ s.maps, ∃ σ : Equiv.Perm (Fin (s.vertices+1)),
      relabel σ H = family (s.vertices+1) r.target := by
  obtain ⟨r,hr,σ,eq⟩ := labelled s registered aligned reject v (eraseVertex v H 3) (edgeLink v H) π base
    (link_uniform v H) card (fun _ he => no_complete_link v H hf he)
  have restore : extendAt v (eraseVertex v H 3) (edgeLink v H) = H := by
    simpa only [extendAt, relabel, Finset.map_eq_image, Fin.coe_succAboveEmb] using reconstruct v H hu
  exact ⟨r,hr,σ,restore ▸ eq⟩

end FleetHelpers.StageExtension
