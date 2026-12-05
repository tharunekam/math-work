import FleetHelpers.Blowup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace FleetHelpers.Blowup

open Finset

variable {W : Type*} [DecidableEq W] {t r : ℕ}

/-- Choose one copy of each vertex of a fixed edge in the balanced blow-up. -/
noncomputable def sectionEdge (e : Finset W) (g : ↥e → Fin t) : Finset (W × Fin t) := by
  classical
  exact e.attach.image (fun x => (x.val, g x))

theorem mem_sectionEdge {e : Finset W} {g : ↥e → Fin t} {x : W} {i : Fin t} :
    (x,i) ∈ sectionEdge e g ↔ ∃ hx : x ∈ e, g ⟨x,hx⟩ = i := by
  classical
  constructor
  · intro h
    obtain ⟨⟨y, hy⟩, _, heq⟩ := mem_image.mp h
    change (y, g ⟨y,hy⟩) = (x,i) at heq
    cases heq
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact mem_image.mpr ⟨⟨x,hx⟩, mem_attach _ _, rfl⟩

theorem card_sectionEdge (e : Finset W) (g : ↥e → Fin t) :
    (sectionEdge e g).card = e.card := by
  classical
  unfold sectionEdge
  rw [card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.fst h)), card_attach]

theorem image_sectionEdge (e : Finset W) (g : ↥e → Fin t) :
    (sectionEdge e g).image Prod.fst = e := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨⟨y,i⟩, hmem, hxy⟩ := mem_image.mp hx
    change y = x at hxy
    subst x
    exact (mem_sectionEdge.mp hmem).choose
  · intro hx
    exact mem_image.mpr ⟨(x, g ⟨x,hx⟩), mem_sectionEdge.mpr ⟨hx, rfl⟩, rfl⟩

theorem sectionEdge_mem_liftFamily [Fintype W] {e : Finset W} {H : Finset (Finset W)}
    (he : e ∈ H) (hr : e.card = r) (g : ↥e → Fin t) :
    sectionEdge e g ∈ liftFamily Prod.fst H r := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, (card_sectionEdge e g).trans hr⟩, ?_, ?_⟩
  · rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj hxy
    change x = y at hxy
    subst y
    obtain ⟨hx, h1⟩ := mem_sectionEdge.mp hxi
    obtain ⟨_, h2⟩ := mem_sectionEdge.mp hyj
    rw [← h1, ← h2]
  · rwa [image_sectionEdge]

/-- The balanced t-fold blow-up contains at least t^r distinct lifts per base edge. -/
theorem card_mul_pow_le_liftFamily [Fintype W] (H : Finset (Finset W))
    (hu : H.IsUniform r) (t : ℕ) :
    H.card * t ^ r ≤ (liftFamily (Prod.fst : W × Fin t → W) H r).card := by
  classical
  let A := (e : ↥H) × (↥e.val → Fin t)
  let output (a : A) := sectionEdge a.1.val a.2
  have hinj : Function.Injective output := by
    rintro ⟨⟨e, he⟩, f⟩ ⟨⟨e', he'⟩, g⟩ h
    change sectionEdge e f = sectionEdge e' g at h
    have hbase : e = e' := by
      simpa only [image_sectionEdge] using congrArg (Finset.image Prod.fst) h
    subst e'
    have hfg : f = g := by
      funext x
      have hmem : (x.val, f x) ∈ sectionEdge e f := mem_sectionEdge.mpr ⟨x.property, rfl⟩
      rw [h] at hmem
      obtain ⟨_, hg⟩ := mem_sectionEdge.mp hmem
      exact hg.symm
    subst g
    rfl
  have hsize : Fintype.card A = H.card * t ^ r := by
    calc
      Fintype.card A = ∑ e : ↥H, t ^ e.val.card := by simp [A, Fintype.card_sigma]
      _ = ∑ _e : ↥H, t ^ r := sum_congr rfl fun e _ => by rw [hu e.val e.property]
      _ = _ := by simp
  have hsub : (univ : Finset A).image output ⊆
      liftFamily (Prod.fst : W × Fin t → W) H r := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact sectionEdge_mem_liftFamily a.1.property (hu _ a.1.property) a.2
  calc
    H.card * t ^ r = Fintype.card A := hsize.symm
    _ = ((univ : Finset A).image output).card := by rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ _ := card_le_card hsub

/-- An extremal bound for any finite type equipped with explicit labels 0,...,n−1. -/
theorem card_le_extremal_of_equiv {V : Type*} [Fintype V] [DecidableEq V] {n k r : ℕ}
    (e : V ≃ Fin n) (H : Finset (Finset V))
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n r k := by
  classical
  let G := H.image (fun s => s.image e)
  have back (s : Finset V) : (s.image e).image e.symm = s := by simp [image_image]
  have inj : Function.Injective (fun s : Finset V => s.image e) := by
    intro s t h
    simpa only [back] using congrArg (Finset.image e.symm) h
  have hG : G ⊆ (univ : Finset (Fin n)).powersetCard r := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective _ e.injective).trans (hu t ht)⟩
  have hfree : ¬ G.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hs, hall⟩
    apply hf
    refine ⟨S.image e.symm, (card_image_of_injective _ e.symm.injective).trans hs, ?_⟩
    intro T hT
    obtain ⟨hTS, hTr⟩ := mem_powersetCard.mp hT
    have hsub : T.image e ⊆ S := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨z, hz, hzx⟩ := mem_image.mp (hTS hx)
      simpa [← hzx] using hz
    have hmem := hall (mem_powersetCard.mpr
      ⟨hsub, (card_image_of_injective _ e.injective).trans hTr⟩)
    obtain ⟨U, hU, hUT⟩ := mem_image.mp hmem
    exact inj hUT ▸ hU
  calc
    H.card = G.card := (card_image_of_injective H inj).symm
    _ ≤ Hypergraph.cliqueExtremalNumber n r k := by
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
      exact Finset.le_sup (f := Finset.card)
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
          ⟨mem_powerset.mpr hG, hfree⟩)

/-- Every finite admissible family yields a lower bound on every multiple of its order. -/
theorem balanced_count_le_extremal {m r k : ℕ} (H : Finset (Finset (Fin m)))
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k)
    (hr : 2 ≤ r) (hk : r ≤ k) (t : ℕ) :
    H.card * t ^ r ≤ Hypergraph.cliqueExtremalNumber (m*t) r k := by
  let G := liftFamily (Prod.fst : Fin m × Fin t → Fin m) H r
  have hG : G.IsUniform r := by
    classical
    intro s hs
    exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
  exact (card_mul_pow_le_liftFamily H hu t).trans
    (card_le_extremal_of_equiv finProdFinEquiv G hG (liftFamily_clique_free _ H hr hk hf))

end FleetHelpers.Blowup
