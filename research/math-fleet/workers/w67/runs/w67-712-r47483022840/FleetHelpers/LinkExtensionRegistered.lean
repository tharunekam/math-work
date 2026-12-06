import FleetHelpers.LinkExtensionCount
import FleetHelpers.BlowupDensity
import Mathlib.Data.Fin.SuccPred

namespace FleetHelpers.LinkExtension

open Finset FleetHelpers.Blowup

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Extend an ordinary family along an injection. A clique of its extension
projects through a left inverse, including when there are isolated extra points. -/
private theorem transfer (f : U → W) (g : W → U) (inv : Function.LeftInverse g f)
    (H : Finset (Finset U)) {r k : ℕ} (hr : 2≤r) (hk : r≤k)
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) :
    let G := H.image (Finset.image f)
    G.IsUniform r ∧ ¬G.ContainsCompleteHypergraph r k ∧ G.card=H.card := by
  classical
  dsimp only
  have back (e : Finset U) : (e.image f).image g = e := by
    ext j
    simp [image_image,Function.comp_def,inv]
  have inj : Function.Injective (Finset.image f) := by
    intro e e' h
    simpa only [back] using congrArg (Finset.image g) h
  constructor
  · intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact (card_image_of_injective _ inv.injective).trans (hu s hs)
  constructor
  · rintro ⟨S,sz,allEdges⟩
    apply hf
    apply clique_projects g H hr hk
    refine ⟨S,sz,?_⟩
    intro e he
    obtain ⟨T,hT,eq⟩ := mem_image.mp (allEdges he)
    subst e
    have ec := (mem_powersetCard.mp he).2
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,?_,by rwa [back]⟩
    intro w hw z hz hab
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact congrArg f (by simpa only [inv a,inv b] using hab)
  · exact card_image_of_injective _ inj

/-- A rank r−2 extremizer on m colours can be relabelled away from each
chosen colour of Fin (m+1). -/
theorem extremal_links {m r k : ℕ} (hm : 0<m) (hr : 4≤r) (hk : r≤k) :
    ∃ L : Fin (m+1) → Finset (Finset (Fin (m+1))),
      (∀ i, (L i).IsUniform (r-2)) ∧
      (∀ i, ¬(L i).ContainsCompleteHypergraph (r-2) (k-2)) ∧
      (∀ i, ∀ e ∈ L i, i∉e) ∧
      ∀ i, (L i).card=Hypergraph.cliqueExtremalNumber m (r-2) (k-2) := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family m
    (show r-2≤k-2 by omega)
  let L := fun i : Fin (m+1) => H.image (Finset.image i.succAbove)
  have facts (i : Fin (m+1)) := transfer i.succAbove (Function.invFun i.succAbove)
    (Function.leftInverse_invFun (Fin.succAbove_right_injective (p := i))) H
    (show 2≤r-2 by omega) (show r-2≤k-2 by omega) hu hf
  refine ⟨L,fun i => (facts i).1,fun i => (facts i).2.1,?_,fun i => (facts i).2.2.trans sz⟩
  intro i e he inside
  obtain ⟨T,_,eq⟩ := mem_image.mp he
  subst e
  obtain ⟨a,_,im⟩ := mem_image.mp inside
  exact Fin.succAbove_ne i a im

/-- Exact finite blow-up inequality for two registered extremal numbers. -/
theorem registered {m r k : ℕ} (hm : 0<m) (hr : 4≤r) (hk : r≤k) (t : ℕ) :
    Hypergraph.cliqueExtremalNumber (m+1) r k*t^r +
      (m+1)*t.choose 2*Hypergraph.cliqueExtremalNumber m (r-2) (k-2)*t^(r-2) ≤
    Hypergraph.cliqueExtremalNumber ((m+1)*t) r k := by
  obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family (m+1) hk
  obtain ⟨L,lu,lf,avoid,count⟩ := extremal_links hm hr hk
  have bound := finite_bound H L hr hk hu hf lu lf avoid t
  simp only [sz,count] at bound
  simpa [Nat.mul_assoc] using bound

end FleetHelpers.LinkExtension
