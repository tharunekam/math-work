import FleetHelpers.BlowupCount

/-! Extend an r-uniform blow-up with repeated colours governed by arbitrary
clique-free (r−2)-uniform links. The construction applies at every rank r ≥ 4. -/

namespace FleetHelpers.LinkExtension

open Finset
open FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

noncomputable def family (f : V → W) (H : Finset (Finset W))
    (L : W → Finset (Finset W)) (r : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard r).filter fun e =>
    (Set.InjOn f (e : Set V) → e.image f ∈ H) ∧
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → f x = f y →
      ∀ T ∈ e.powersetCard (r-2), x ∉ T → y ∉ T →
        T ∈ liftFamily f (L (f x)) (r-2)

theorem uniform (f : V → W) (H : Finset (Finset W))
    (L : W → Finset (Finset W)) (r : ℕ) : (family f H L r).IsUniform r := by
  classical
  exact fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem lift_subset (f : V → W) (H : Finset (Finset W))
    (L : W → Finset (Finset W)) (r : ℕ) :
    liftFamily f H r ⊆ family f H L r := by
  classical
  intro e he
  obtain ⟨sz,inj,edge⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨sz,fun _ => edge,?_⟩
  intro x hx y hy xy eq
  exact (xy (inj hx hy eq)).elim

/-- A clique containing a colliding pair would project its remaining k−2
points to a clique in the link of their common colour. -/
theorem clique_free (f : V → W) (H : Finset (Finset W))
    (L : W → Finset (Finset W)) {r k : ℕ} (hr : 4 ≤ r) (hk : r ≤ k)
    (base : ¬ H.ContainsCompleteHypergraph r k)
    (links : ∀ i, ¬ (L i).ContainsCompleteHypergraph (r-2) (k-2)) :
    ¬ (family f H L r).ContainsCompleteHypergraph r k := by
  classical
  rintro ⟨S,sz,allEdges⟩
  have inj : Set.InjOn f (S : Set V) := by
    intro x hx y hy eq
    by_contra distinct
    have xS : x ∈ S := hx
    have yS : y ∈ S := hy
    have yRest : y ∈ S.erase x := mem_erase.mpr ⟨Ne.symm distinct,yS⟩
    let U := (S.erase x).erase y
    have count : U.card = k-2 := by
      rw [U,card_erase_of_mem yRest,card_erase_of_mem xS,sz]
      omega
    apply links (f x)
    apply clique_projects f (L (f x)) (by omega) (by omega)
    refine ⟨U,count,?_⟩
    intro T hT
    obtain ⟨sub,tSize⟩ := mem_powersetCard.mp hT
    have noX : x ∉ T := fun h => (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl
    have noY : y ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
    let e := insert x (insert y T)
    have er : e.card = r := by
      have outside : x ∉ insert y T := by simp [distinct,noX]
      rw [e,card_insert_of_notMem outside,card_insert_of_notMem noY,tSize]
      omega
    have tS : T ⊆ S := fun i hi => (mem_erase.mp (mem_erase.mp (sub hi)).2).2
    have eS : e ⊆ S := insert_subset xS (insert_subset yS tS)
    have legal := (mem_filter.mp (allEdges (mem_powersetCard.mpr ⟨eS,er⟩))).2.2
    have tsub : T ⊆ e := fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
    exact legal x (by simp [e]) y (by simp [e]) distinct eq T
      (mem_powersetCard.mpr ⟨tsub,tSize⟩) noX noY
  apply base
  apply clique_projects f H (by omega) hk
  refine ⟨S,sz,?_⟩
  intro e he
  obtain ⟨sub,ec⟩ := mem_powersetCard.mp he
  have restricted : Set.InjOn f (e : Set V) := fun _ hx _ hy h => inj (sub hx) (sub hy) h
  have legal := (mem_filter.mp (allEdges he)).2.1
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,restricted,legal restricted⟩

end FleetHelpers.LinkExtension
