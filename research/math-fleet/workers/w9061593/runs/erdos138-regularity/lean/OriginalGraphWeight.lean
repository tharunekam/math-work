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
  calc
    _ = ((balancedHeights B).image f).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card sub

variable {G Z V : Type*} [Fintype G] [AddCommGroup G] [AddCommGroup Z] [AddCommGroup V]
  {m : ℕ}

/-- The original empirical mass of a single output at a single physical height. -/
noncomputable def originalMarkWeight (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (h : Fin m → G) (k : Z × V) : ℝ := by
  classical
  let O := OMA.OriginalRectangleMass.validOriginalOrigins A h k.1
  let L (x : Fin m → G) := OMA.MixedDifferenceFaces.mixed F x (x+h) k.1
  exact ((O.filter fun x => L x=k.2).card : ℝ)/(Fintype.card (Fin m → G):ℝ)

theorem original_weight_marginal_le_one [Fintype V] (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (h : Fin m → G) (z : Z) :
    (∑ v : V, originalMarkWeight A F h (z,v)) ≤ 1 := by
  classical
  let X := Fin m → G
  have nx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  let O := OMA.OriginalRectangleMass.validOriginalOrigins A h z
  let L (x : X) := OMA.MixedDifferenceFaces.mixed F x (x+h) z
  have eq : (∑ v : V, (O.filter fun x => L x=v).card)=O.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter O (univ : Finset V) L
  change (∑ v : V, ((O.filter fun x => L x=v).card:ℝ)/(Fintype.card X:ℝ)) ≤ 1
  rw [←sum_div,div_le_iff₀ nx,one_mul,←Nat.cast_sum,eq]
  exact_mod_cast Finset.card_le_univ O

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
    calc
      _ ≤ ∑ _z : Z, (1:ℝ) := sum_le_sum (fun z _ => original_weight_marginal_le_one A F h z)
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

/-- Direct interface to the shared physical probe argument. At every selected
direction all quantities in the neighborhood are constructed from the original F,
including the left cutoff and both right copies of its empirical output weight. -/
theorem original_visible_probe_neighborhood [Fintype Z] [Fintype V] [DecidableEq Z]
    [DecidableEq G] [DecidableEq V] (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^m)
    let α := μ₀/4
    let η := (α/(m:ℝ))^m
    let e := α^4*η^4
    let p := (Fintype.card Z:ℝ)
    ∃ T : Finset (Fin m → G), μ₀/2*(Fintype.card (Fin m → G):ℝ) ≤ T.card ∧
      ∀ h ∈ T, let μ := originalMarkWeight A F h
        let L (i : Z × V) := if e/16 ≤ μ i then μ i else 0
        (e^2/32)*p^2 ≤ interaction L (fun x => (μ x)^2) (normalizedPairSums p μ) := by
  classical
  intro μ₀ α η e p
  have hp : 0 < p := by exact_mod_cast Fintype.card_pos
  have hα : 0 ≤ α := div_nonneg (pow_nonneg hd.le _) (by norm_num)
  have hη : 0 ≤ η := pow_nonneg (div_nonneg hα (by positivity)) _
  have he : 0 ≤ e := mul_nonneg (pow_nonneg hα _) (pow_nonneg hη _)
  obtain ⟨T,many,models⟩ := frequent_original_modal_vertical_models m hm A F hd density horizontal vertical
  refine ⟨T,many,?_⟩
  intro h hh
  obtain ⟨_,B,tag,C,rows,law,all⟩ := models h hh
  let μ := originalMarkWeight A F h
  let E := B.image fun z => (z,tag z)
  have caps := original_weight_caps A F h
  have heavy : ∀ i ∈ E, η ≤ μ i := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact weight_on_modal_fiber A F h z (tag z) (C z) (all z hz).2.1 (all z hz).2.2
  have graph : α^4*p^3 ≤ E.addEnergy E := by
    have q : α^4*p^3 ≤ (balancedHeights B).card := by
      apply (mul_le_mul_iff_left₀ hp).mp
      calc
        _ = (α*p)^4 := by ring
        _ ≤ (B.card:ℝ)^4 := pow_le_pow_left₀ (mul_nonneg hα hp.le) rows 4
        _ ≤ _ := by exact_mod_cast balanced_heights_size B
    exact q.trans (by exact_mod_cast modal_graph_energy B tag law)
  have emp := heavy_subset_supplies_weighted_energy hp hη μ (fun i => (caps.1 i).1) E heavy
  have genuine : e*p^2 ≤ interaction μ μ (normalizedPairSums p μ) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = η^4*(α^4*p^3) := by dsimp only [e]; ring
      _ ≤ η^4*(E.addEnergy E:ℝ) := mul_le_mul_of_nonneg_left graph (pow_nonneg hη _)
      _ ≤ _ := emp
  exact visible_neighborhood_from_original_energy hp he μ
    (fun i => (caps.1 i).1) (fun i => (caps.1 i).2) caps.2 genuine

end E138Regularity.OriginalMixedMark
