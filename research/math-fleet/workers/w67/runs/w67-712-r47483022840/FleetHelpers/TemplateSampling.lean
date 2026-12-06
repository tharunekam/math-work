import FleetHelpers.MaximalColourWords
import FleetHelpers.Density
import FleetHelpers.BlowupCount

/-! Independent vertex colours realizing a symmetric tetrahedron-free relation. -/

namespace FleetHelpers.TemplateSampling

open Finset FleetHelpers.SaturatedTemplate

variable {C V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edges (P : C → C → C → Prop) (χ : V → C) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun e =>
    ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e, a ≠ b → a ≠ c → b ≠ c → P (χ a) (χ b) (χ c)

theorem triple_mem {P : C → C → C → Prop} (sym : Symmetry P) (χ : V → C) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Finset V) ∈ edges P χ ↔ P (χ a) (χ b) (χ c) := by
  classical
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2 a (by simp) b (by simp) c (by simp) hab hac hbc
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩⟩,?_⟩
    have h₁ := sym.last h
    have h₂ := sym.first h
    have h₃ := sym.last h₂
    have h₄ := sym.first h₁
    have h₅ := sym.first h₃
    intro i hi j hj k hk hij hik hjk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hk
    grind

theorem uniform (P : C → C → C → Prop) (χ : V → C) : (edges P χ).IsUniform 3 := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private theorem clique_free {P : C → C → C → Prop} (sym : Symmetry P)
    (free : Free P) (χ : V → C) : ¬ (edges P χ).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨S, size, full⟩
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let f : Fin 4 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have face (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      P (χ (f i)) (χ (f j)) (χ (f k)) := by
    have hab := f.injective.ne hij
    have hac := f.injective.ne hik
    have hbc := f.injective.ne hjk
    apply (triple_mem sym χ hab hac hbc).mp
    apply full
    exact mem_powersetCard.mpr
      ⟨insert_subset (e i).property (insert_subset (e j).property (singleton_subset_iff.mpr (e k).property)),
       card_eq_three.mpr ⟨f i,f j,f k,hab,hac,hbc,rfl⟩⟩
  exact free _ _ _ _ ⟨face 0 1 2 (by decide) (by decide) (by decide),
    face 0 1 3 (by decide) (by decide) (by decide),
    face 0 2 3 (by decide) (by decide) (by decide),
    face 1 2 3 (by decide) (by decide) (by decide)⟩

private theorem card_le {P : C → C → C → Prop} (sym : Symmetry P) (free : Free P)
    (n : ℕ) (χ : Fin n → C) : (edges P χ).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (uniform P χ) (clique_free sym free χ)

variable [Fintype C]

noncomputable def accepted (P : C → C → C → Prop) : Finset (C × C × C) := by
  classical
  exact Finset.univ.filter fun t => P t.1 t.2.1 t.2.2

private def splitColors (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (V → C) ≃ (C × C × C) × ({v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → C) where
  toFun χ := ((χ a, χ b, χ c), fun v => χ v.1)
  invFun t v := if ha : v = a then t.1.1 else if hb : v = b then t.1.2.1
    else if hc : v = c then t.1.2.2 else t.2 ⟨v, ha, hb, hc⟩
  left_inv χ := by
    funext v
    by_cases ha : v = a <;> by_cases hb : v = b <;> by_cases hc : v = c <;> simp_all
  right_inv t := by
    rcases t with ⟨⟨A, B, C⟩, rest⟩
    apply Prod.ext
    · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · funext v
      simp [v.property.1, v.property.2.1, v.property.2.2]


private theorem colorings_containing {P : C → C → C → Prop} (sym : Symmetry P) (e : Finset V) (he : e.card = 3) :
    Fintype.card C ^ 3 *
      ((Finset.univ : Finset (V → C)).filter (fun χ => e ∈ edges P χ)).card =
        (accepted P).card * Fintype.card (V → C) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp he
  let R := {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → C
  let E : (V → C) ≃ (C × C × C) × R := splitColors a b c hab hac hbc
  let A := (Finset.univ : Finset (V → C)).filter
    (fun χ => ({a,b,c} : Finset V) ∈ edges P χ)
  have himage : A.map E.toEmbedding = accepted P ×ˢ (Finset.univ : Finset R) := by
    ext t
    constructor
    · intro h
      obtain ⟨χ,hχ,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (triple_mem sym χ hab hac hbc).mp (Finset.mem_filter.mp hχ).2⟩,Finset.mem_univ _⟩
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        E.apply_symm_apply t⟩
      apply (triple_mem sym (E.symm t) hab hac hbc).mpr
      change P (E (E.symm t)).1.1 (E (E.symm t)).1.2.1 (E (E.symm t)).1.2.2
      rw [E.apply_symm_apply]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
  have hcard : A.card = (accepted P).card * Fintype.card R := by
    simpa only [Finset.card_map,Finset.card_product,Finset.card_univ] using congrArg Finset.card himage
  have hsize : Fintype.card (V → C) = Fintype.card C ^ 3 * Fintype.card R := by
    simpa [pow_succ,Nat.mul_assoc] using Fintype.card_congr E
  change _ * A.card = _
  rw [hcard,hsize]
  ring

private theorem filter_card_sum {T : Type*} (z : Finset T) (p : T → Prop) [DecidablePred p] :
    (z.filter p).card = ∑ i ∈ z, (if p i then 1 else 0 : ℕ) :=
  (Finset.sum_boole (R := ℕ) p z).symm

/-- Double-counting all colorings produces a lower bound with the exact
number of accepted ordered color triples as its coefficient. -/
theorem averaged [Nonempty C] {P : C → C → C → Prop} (sym : Symmetry P) (free : Free P) (n : ℕ) :
    (accepted P).card * n.choose 3 ≤
      Fintype.card C ^ 3 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  let T : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3
  let X := Fin n → C
  let w := Fintype.card C ^ 3
  let ex := Hypergraph.cliqueExtremalNumber n 3 4
  have hrow (χ : X) : (edges P χ).card =
      ∑ e ∈ T, (if e ∈ edges P χ then 1 else 0 : ℕ) := by
    apply Finset.card_eq_sum_ite
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,uniform P χ e he⟩
  have hsum : (∑ χ : X, w * (edges P χ).card) =
      (accepted P).card * (n.choose 3) * Fintype.card X := by
    calc
      _ = ∑ χ : X, ∑ e ∈ T, w * (if e ∈ edges P χ then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [hrow,Finset.mul_sum]
      _ = ∑ e ∈ T, ∑ χ : X, w * (if e ∈ edges P χ then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ _e ∈ T, (accepted P).card * Fintype.card X := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.mul_sum,← filter_card_sum]
        exact colorings_containing sym e (Finset.mem_powersetCard.mp he).2
      _ = _ := by simp [T,Nat.mul_assoc,Nat.mul_comm]
  have hle : (∑ χ : X, w * (edges P χ).card) ≤ (w*ex) * Fintype.card X := by
    calc
      _ ≤ ∑ _χ : X, w*ex := Finset.sum_le_sum fun χ _ => Nat.mul_le_mul_left w (card_le sym free n χ)
      _ = _ := by simp [Nat.mul_comm]
  rw [hsum] at hle
  by_contra hn
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) (Fintype.card_pos (α := X))).not_ge hle

/-- A uniform finite colour alphabet may have several letters representing the same colour. -/
theorem density [Nonempty C] {P : C → C → C → Prop} (sym : Symmetry P) (free : Free P)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    ((accepted P).card : ℝ) / (Fintype.card C : ℝ)^3 ≤ d := by
  apply FleetHelpers.Erdos712.le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have pos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : ((accepted P).card : ℝ) * (n.choose 3 : ℝ) ≤
      (Fintype.card C : ℝ)^3 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast averaged sym free n
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos pos 3)).mpr (by simpa only [mul_comm (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)] using h)

/-- Multiplicities of the three independently sampled colours are counted separately. -/
noncomputable def orderedWeight {I : Type*} [Fintype I] (P : I → I → I → Prop)
    (m : I → ℕ) : ℕ := by
  classical
  exact ∑ i, m i * (∑ j, m j * (∑ k, m k * (if P i j k then 1 else 0)))

private theorem clone_count {I : Type*} [Fintype I] (P : I → I → I → Prop)
    (m : I → ℕ) :
    (accepted (fun a b c : Σ i, Fin (m i) => P a.1 b.1 c.1)).card = orderedWeight P m := by
  classical
  simp only [accepted, card_filter, Fintype.sum_prod_type, Fintype.sum_sigma,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, orderedWeight]

/-- Rational weights with a common positive denominator, including zero-weight colours. -/
theorem clone_density {I : Type*} [Fintype I] {P : I → I → I → Prop}
    (sym : Symmetry P) (free : Free P) (m : I → ℕ) (hm : 0 < ∑ i, m i)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    (orderedWeight P m : ℝ) / ((∑ i, m i : ℕ) : ℝ)^3 ≤ d := by
  classical
  let C := Σ i, Fin (m i)
  let Q := fun a b c : C => P a.1 b.1 c.1
  have card : Fintype.card C = ∑ i, m i := by simp [C]
  letI : Nonempty C := Fintype.card_pos_iff.mp (card.symm ▸ hm)
  have sy : Symmetry Q := ⟨fun h => sym.first h, fun h => sym.last h⟩
  have fr : Free Q := fun a b c e h => free a.1 b.1 c.1 e.1 h
  have counted : (accepted Q).card = orderedWeight P m := clone_count P m
  simpa only [counted, card] using density sy fr hd

end FleetHelpers.TemplateSampling
