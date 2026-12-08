import GenuineModalQuadrupleEnergy
import OriginalPairEnergyIdentity

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.OriginalMixedMark

open E138Regularity.OriginalWeightedNeighborhood

/-- Lifting each real height to its Freiman output retains every correctly
balanced quadruple, including repetitions. -/
theorem modal_graph_energy {Z V : Type*} [Fintype Z] [AddCommGroup Z] [DecidableEq Z]
    [AddCommGroup V] [DecidableEq V] (B : Finset Z) (tag : Z → V)
    (law : IsAddFreimanHom 2 (B : Set Z) Set.univ tag) :
    (balancedHeights B).card ≤ (B.image fun z => (z,tag z)).addEnergy (B.image fun z => (z,tag z)) := by
  classical
  let g (z : Z) := (z,tag z)
  let E := B.image g
  let f (u : Quad Z) : Quad (Z × V) := ((g u.1.1,g u.1.2),(g u.2.1,g u.2.2))
  have inj : Function.Injective f := fun a b h =>
    congrArg (fun u : Quad (Z × V) => ((u.1.1.1,u.1.2.1),(u.2.1.1,u.2.2.1))) h
  have lift (z : Z) (hz : z ∈ B) : g z ∈ E := mem_image_of_mem g hz
  have sub : (balancedHeights B).image f ⊆ balancedHeights E := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨dom,bal⟩ := mem_filter.mp hu
    obtain ⟨lh,rh⟩ := mem_product.mp dom
    obtain ⟨h1,h2⟩ := mem_product.mp lh
    obtain ⟨h3,h4⟩ := mem_product.mp rh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨lift _ h1,lift _ h2⟩,
      mem_product.mpr ⟨lift _ h3,lift _ h4⟩⟩,Prod.ext bal (law.add_eq_add h1 h2 h3 h4 bal)⟩
  rw [addEnergy_eq_card_filter]
  exact (card_image_of_injective (balancedHeights B) inj).ge.trans (by
    simpa only [card_image_of_injective _ inj] using card_le_card sub)

variable {G Z V : Type*} [Fintype G] [AddCommGroup G] [AddCommGroup Z] [AddCommGroup V]
  {m : ℕ}

/-- The original empirical mass of a single output at a single physical height. -/
noncomputable def originalMarkWeight (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (h : Fin m → G) (k : Z × V) : ℝ := by
  classical
  let O := OMA.OriginalRectangleMass.validOriginalOrigins A h k.1
  let L (x : Fin m → G) := OMA.MixedDifferenceFaces.mixed F x (x+h) k.1
  exact ((O.filter fun x => L x=k.2).card : ℝ)/(Fintype.card (Fin m → G):ℝ)

theorem original_weight_caps [Fintype Z] [Fintype V] (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (h : Fin m → G) :
    (∀ k, 0 ≤ originalMarkWeight A F h k ∧ originalMarkWeight A F h k ≤ 1) ∧
      (∑ k, originalMarkWeight A F h k) ≤ Fintype.card Z := by
  classical
  let X := Fin m → G
  have nx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro k
    unfold originalMarkWeight
    refine ⟨by positivity,(div_le_iff₀ nx).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast Finset.card_le_univ _
  · rw [Fintype.sum_prod_type]
    have fiber (z : Z) : (∑ v : V, originalMarkWeight A F h (z,v)) ≤ 1 := by
      let O := OMA.OriginalRectangleMass.validOriginalOrigins A h z
      let L (x : X) := OMA.MixedDifferenceFaces.mixed F x (x+h) z
      have eq : (∑ v : V, (O.filter fun x => L x=v).card)=O.card := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter O (univ : Finset V) L
      change (∑ v : V, ((O.filter fun x => L x=v).card:ℝ)/(Fintype.card X:ℝ)) ≤ 1
      rw [←sum_div,div_le_iff₀ nx,one_mul,←Nat.cast_sum,eq]
      exact_mod_cast Finset.card_le_univ O
    calc
      _ ≤ ∑ _z : Z, (1:ℝ) := sum_le_sum (fun z _ => fiber z)
      _ = _ := by simp

/-- Boolean marks and subset masks describe exactly the same vertices. -/
theorem bool_mask_of_registration (A : Finset ((Fin m → G) × Z)) (x h : Fin m → G) (z : Z)
    (yes : ∀ S : Finset (Fin m), (corner x h S,z) ∈ A) :
    x ∈ OMA.OriginalRectangleMass.validOriginalOrigins A h z := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro v
  let S := univ.filter fun i => v i=false
  have eq : OMA.OriginalRectangleMass.actualCorner v x (x+h)=corner x h S := by
    funext i
    cases hval : v i <;> simp [OMA.OriginalRectangleMass.actualCorner,corner,S,hval,Pi.add_apply]
  rw [eq]
  exact yes S

/-- A represented modal fiber is lower-bounded inside the uncensored genuine
weight; its defining probability does not depend on the choices of a model. -/
theorem weight_on_modal_fiber (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (z : Z) (v : V) (C : Finset (Fin m → G)) {η : ℝ}
    (mass : η*(Fintype.card (Fin m → G):ℝ) ≤ C.card)
    (realizes : ∀ x ∈ C, (∀ S, (corner x h S,z) ∈ A) ∧
      OMA.MixedDifferenceFaces.mixed F x (x+h) z=v) :
    η ≤ originalMarkWeight A F h (z,v) := by
  classical
  unfold originalMarkWeight
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos :
    0 < (Fintype.card (Fin m → G):ℝ))).mpr
  apply mass.trans
  exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
    ⟨bool_mask_of_registration A x h z (realizes x hx).1,(realizes x hx).2⟩)

end E138Regularity.OriginalMixedMark
