import FleetHelpers.PhysicalFibrePatterns

/-! A type-injective companion criterion and a generic disjoint counting
bridge for several repeated fibres, including singleton tails.
Candidate source; the official compiler and axiom replay is pending. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset FleetHelpers.Blowup

variable {V W Q C : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
  [Fintype Q] [DecidableEq Q]

omit [DecidableEq V] in
/-- A physical type link accepts every correctly sized type transversal. -/
theorem type_transversal_mem (g : V → Q) {T : Finset V} {p : ℕ}
    (sz : T.card = p) (inj : Set.InjOn g (T : Set V)) :
    T ∈ liftFamily g ((univ : Finset Q).powersetCard p) p := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,inj,?_⟩
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_image_of_injOn inj).trans sz⟩

/-- The full companion of each repeated colour may be checked by its own
type map. The repeated fibres can have different sizes and singleton tails.
This uses the actual physical family rather than a projected edge count. -/
theorem mixed_type_mem (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
    (g : W → ℕ → V → Q) {r : ℕ} {e : Finset V}
    (sz : e.card = r) (collision : ¬ Set.InjOn f (e : Set V))
    (types : ∀ i, 2 ≤ (e.filter (fun x => f x = i)).card →
      let s := (e.filter (fun x => f x = i)).card
      let T := e.filter (fun x => f x ≠ i)
      2 ≤ T.card ∧ T.card = r-s ∧ Set.InjOn (g i s) (T : Set V) ∧
        L i s = liftFamily (g i s) ((univ : Finset Q).powersetCard (r-s)) (r-s)) :
    e ∈ family f H L I r := by
  classical
  apply (mem_iff_full_fibres f H L I r e).mpr
  refine ⟨sz,fun h => (collision h).elim,?_⟩
  intro i hi
  obtain ⟨ht,hcard,hinj,heq⟩ := types i hi
  right
  refine ⟨ht,?_⟩
  rw [heq]
  exact type_transversal_mem _ hcard hinj

variable [DecidableEq C]

omit [DecidableEq C] in
/-- Any injective enumeration of extra physical edges having at least two
repeated colours adds its exact code cardinality to a single-repeat family.
The codes may have singleton companions and arbitrary admissible patterns. -/
theorem add_encoded_bound {N r k : ℕ} (lab : V ≃ Fin N)
    (f : V → W) (H : Finset (Finset W)) (L : W → ℕ → Finset (Finset V))
    (I : W → Finset (Finset V)) (G : Finset (Finset V))
    (codes : Finset C) (encode : C → Finset V)
    (hr : 4 ≤ r) (hk : r ≤ k)
    (base : ¬ H.ContainsCompleteHypergraph r k)
    (links : ∀ i s, 2 ≤ s → s ≤ r-2 →
      ¬ (L i s).ContainsCompleteHypergraph (r-s) (k-s))
    (inside : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k)
    (gsub : G ⊆ family f H L I r)
    (gone : ∀ e ∈ G, (repeatColours f e).card ≤ 1)
    (injective : Set.InjOn encode (codes : Set C))
    (legal : ∀ c ∈ codes, encode c ∈ family f H L I r)
    (many : ∀ c ∈ codes, 2 ≤ (repeatColours f (encode c)).card) :
    G.card + codes.card ≤ Hypergraph.cliqueExtremalNumber N r k := by
  classical
  have sub : codes.image encode ⊆ family f H L I r := by
    intro e he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp he
    exact legal c hc
  have apart : Disjoint G (codes.image encode) := by
    apply disjoint_left.mpr
    intro e hg he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp he
    have h₁ := gone _ hg
    have h₂ := many c hc
    omega
  calc
    G.card + codes.card = G.card + (codes.image encode).card := by
      rw [card_image_of_injOn injective]
    _ = (G ∪ codes.image encode).card := (card_union_of_disjoint apart).symm
    _ ≤ (family f H L I r).card := card_le_card (union_subset gsub sub)
    _ ≤ _ := card_le_extremal_of_equiv lab _ (uniform f H L I r)
      (clique_free f H L I hr hk base links inside)

end FleetHelpers.PhysicalMultiplicityLink
