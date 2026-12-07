import FleetHelpers.MultiplicityLinkCount
import FleetHelpers.LinkExtensionRegistered

/-! Transport ordinary internal families into each monochromatic clone block.
The registered count below specializes every selected multiplicity link to
its actual lower-rank extremal number. Awaiting official compiler replay. -/

namespace FleetHelpers.MultiplicityLink

open Finset FleetHelpers.Blowup

variable {n r k t : ℕ}

noncomputable def internalLift (I : Fin n → Finset (Finset (Fin t))) (i : Fin n) :
    Finset (Finset (Fin n × Fin t)) :=
  (I i).image (Finset.image (Prod.mk i))

private theorem internal_projection (i : Fin n) (e : Finset (Fin t)) :
    (e.image (Prod.mk i)).image Prod.snd = e := by
  ext x
  simp [image_image,Function.comp_def]

theorem internalLift_subset (I : Fin n → Finset (Finset (Fin t)))
    (u : ∀ i, (I i).IsUniform r) (i : Fin n) :
    internalLift I i ⊆ liftFamily (Prod.snd : Fin n × Fin t → Fin t) (I i) r := by
  classical
  intro e he
  obtain ⟨T,hT,rfl⟩ := mem_image.mp he
  have ec : (T.image (Prod.mk i)).card = r :=
    (card_image_of_injective _ (fun x y h => congrArg Prod.snd h)).trans (u i T hT)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,?_,?_⟩
  · intro x hx y hy eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact congrArg (Prod.mk i) eq
  · rwa [internal_projection]

theorem internalLift_free (I : Fin n → Finset (Finset (Fin t)))
    (hr : 2 ≤ r) (hk : r ≤ k)
    (u : ∀ i, (I i).IsUniform r)
    (hf : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k) (i : Fin n) :
    ¬ (internalLift I i).ContainsCompleteHypergraph r k := by
  rintro ⟨S,sz,edges⟩
  apply hf i
  exact clique_projects Prod.snd (I i) hr hk
    ⟨S,sz,fun _ he => internalLift_subset I u i (edges he)⟩

/-- Distinct internal blocks contribute additively, since every nonempty
monochromatic edge recovers its unique colour from any vertex. -/
theorem internal_count (I : Fin n → Finset (Finset (Fin t)))
    (hr : 1 ≤ r) (u : ∀ i, (I i).IsUniform r) :
    (∑ i, (I i).card) ≤ (monoFamily (internalLift I) r).card := by
  classical
  let A := (i : Fin n) × ↥(I i)
  let output (a : A) := a.2.val.image (Prod.mk a.1)
  have inj : Function.Injective output := by
    rintro ⟨i,⟨e,he⟩⟩ ⟨j,⟨f,hf⟩⟩ eq
    change e.image (Prod.mk i) = f.image (Prod.mk j) at eq
    have ec := u i e he
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < e.card by omega)
    have inside : (i,a) ∈ f.image (Prod.mk j) :=
      eq ▸ mem_image.mpr ⟨a,ha,rfl⟩
    obtain ⟨b,_,hba⟩ := mem_image.mp inside
    have ij : i = j := (congrArg Prod.fst hba).symm
    subst j
    have ef : e = f := by
      simpa only [internal_projection] using congrArg (Finset.image Prod.snd) eq
    subst f
    rfl
  have hsub : (univ : Finset A).image output ⊆ monoFamily (internalLift I) r := by
    intro e he
    obtain ⟨⟨i,⟨T,hT⟩⟩,_,rfl⟩ := mem_image.mp he
    have ec : (T.image (Prod.mk i)).card = r :=
      (card_image_of_injective _ (fun x y h => congrArg Prod.snd h)).trans (u i T hT)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,i,?_,?_⟩
    · exact mem_image.mpr ⟨T,hT,rfl⟩
    · intro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      rfl
  calc
    _ = Fintype.card A := by simp [A,Fintype.card_sigma]
    _ = ((univ : Finset A).image output).card := by rw [card_image_of_injective _ inj,card_univ]
    _ ≤ _ := card_le_card hsub

theorem finite_with_internal (H : Finset (Finset (Fin n)))
    (L : Fin n → ℕ → Finset (Finset (Fin n)))
    (I : Fin n → Finset (Finset (Fin t)))
    (S : Finset ℕ) (hr : 4 ≤ r) (hk : r ≤ k)
    (allowed : ∀ s ∈ S, 2 ≤ s ∧ s ≤ r-2)
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k)
    (lu : ∀ s ∈ S, ∀ i, (L i s).IsUniform (r-s))
    (lf : ∀ i s, 2 ≤ s → s ≤ r-2 →
      ¬ (L i s).ContainsCompleteHypergraph (r-s) (k-s))
    (avoid : ∀ s ∈ S, ∀ i, ∀ e ∈ L i s, i ∉ e)
    (iu : ∀ i, (I i).IsUniform r)
    (ic : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k) :
    H.card*t^r + (∑ s : ↥S, ∑ i : Fin n, t.choose s.val*(L i s.val).card*t^(r-s.val)) +
      (∑ i, (I i).card) ≤ Hypergraph.cliqueExtremalNumber (n*t) r k := by
  exact (Nat.add_le_add_left (internal_count I (by omega) iu) _).trans
    (finite_bound H L (internalLift I) S hr hk allowed hu hf lu lf avoid
      (internalLift_free I (by omega) hk iu ic))

/-- For any multiplicity with at least two companion vertices, use the
existing registered paired-link transport with shifted parameters. -/
private theorem shifted_links {m r k s : ℕ} (hm : 0<m) (hk : r≤k)
    (hs : s ≤ r-2) (hr : 4 ≤ r) :
    ∃ L : Fin (m+1) → Finset (Finset (Fin (m+1))),
      (∀ i, (L i).IsUniform (r-s)) ∧
      (∀ i, ¬(L i).ContainsCompleteHypergraph (r-s) (k-s)) ∧
      (∀ i, ∀ e ∈ L i, i∉e) ∧
      ∀ i, (L i).card=Hypergraph.cliqueExtremalNumber m (r-s) (k-s) := by
  have hr' : 4 ≤ r-s+2 := by omega
  have hk' : r-s+2 ≤ k-s+2 := by omega
  have er : r-s+2-2 = r-s := by omega
  have ek : k-s+2-2 = k-s := by omega
  simpa only [er,ek] using FleetHelpers.LinkExtension.extremal_links hm hr' hk'

/-- The registered exact finite inequality, including any set of selected
multiplicities, and n optimal independent internal families. The limiting
inequality follows only after taking the fixed-base-size clone limit. -/
theorem registered {m r k : ℕ} (hm : 0<m) (hr : 4≤r) (hk : r≤k)
    (S : Finset ℕ) (allowed : ∀ s ∈ S, 2≤s ∧ s≤r-2) (t : ℕ) :
    Hypergraph.cliqueExtremalNumber (m+1) r k*t^r +
      (∑ s : ↥S, (m+1)*t.choose s.val*
        Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val)*t^(r-s.val)) +
      (m+1)*Hypergraph.cliqueExtremalNumber t r k ≤
      Hypergraph.cliqueExtremalNumber ((m+1)*t) r k := by
  classical
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family (m+1) hk
  obtain ⟨J,ju,jf,jz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family t hk
  have all (s : ℕ) (hs : s ≤ r-2) := shifted_links hm hk hs hr
  let L (i : Fin (m+1)) (s : ℕ) :=
    if hs : s ≤ r-2 then (all s hs).choose i else ∅
  have facts (s : ℕ) (hs : s ≤ r-2) :
      (∀ i, (L i s).IsUniform (r-s)) ∧
      (∀ i, ¬(L i s).ContainsCompleteHypergraph (r-s) (k-s)) ∧
      (∀ i, ∀ e ∈ L i s, i∉e) ∧
      ∀ i, (L i s).card=Hypergraph.cliqueExtremalNumber m (r-s) (k-s) := by
    simpa only [L,dif_pos hs] using (all s hs).choose_spec
  have main := finite_with_internal H L (fun _ => J) S hr hk allowed hu hf
    (fun s hs => (facts s (allowed s hs).2).1)
    (fun i s _ hs => (facts s hs).2.1 i)
    (fun s hs => (facts s (allowed s hs).2).2.2.1)
    (fun _ => ju) (fun _ => jf)
  have count (s : ↥S) (i : Fin (m+1)) :
      (L i s.val).card = Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val) :=
    (facts s.val (allowed s.val s.property).2).2.2.2 i
  simp only [sz,count,jz] at main
  simpa [Nat.mul_assoc] using main

end FleetHelpers.MultiplicityLink
