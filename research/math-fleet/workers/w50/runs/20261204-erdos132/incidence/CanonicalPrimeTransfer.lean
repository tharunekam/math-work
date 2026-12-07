import FiniteRareTransfer
import OMAStatements.S_erdos_132

namespace Erdos132.CanonicalPrimeTransfer

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances minRareCount)
open UniformFiniteProfile (sq labels)
open FiniteRareTransfer (multiplicity rareLabels planeRareCount)
open scoped Classical

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem metric_sq (x y : Plane) :
    (dist x y)^2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private def pairEmbedding (A : Finset Plane) :
    ({x : Plane // x ∈ A} × {x : Plane // x ∈ A}) ↪ (Plane × Plane) where
  toFun e := (e.1.val,e.2.val)
  inj' := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))

/-- Convert the indexed squared-label lower bound into the actual OMA
rare-distance predicate. This direction does not need an even-cardinality
lemma: two reversed realized edges give the positive lower threshold,
and an ordered count at most 2n gives the upper threshold after division. -/
theorem indexed_le_canonical (A : Finset Plane) :
    planeRareCount (fun (i : {x : Plane // x ∈ A}) (k : Fin 2) => i.val k)
      ≤ (rareDistances A).card := by
  classical
  let V := {x : Plane // x ∈ A}
  let P : V → Fin 2 → ℝ := fun i k => i.val k
  let S : Finset (V × V) := univ.filter (fun e => e.1 ≠ e.2)
  let f : V × V → ℝ := fun e => dist e.1.val e.2.val
  have hmap : A.offDiag = S.map (pairEmbedding A) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
      refine mem_map.mpr ⟨(⟨x,hx⟩,⟨y,hy⟩), ?_, rfl⟩
      apply mem_filter.mpr
      exact ⟨mem_univ _,fun eq => hne (congrArg Subtype.val eq)⟩
    · intro h
      obtain ⟨⟨i,j⟩,hij,h⟩ := mem_map.mp h
      have hn : i ≠ j := (mem_filter.mp hij).2
      change (i.val,j.val) = (x,y) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact mem_offDiag.mpr ⟨i.property,j.property,fun eq => hn (Subtype.ext eq)⟩
  have hfiber (d : ℝ) : pairMultiplicity A d = multiplicity S f d / 2 := by
    simp only [pairMultiplicity,hmap,filter_map,card_map,multiplicity,
      Function.comp_def,pairEmbedding,f]
  have himage : A.offDiag.image (fun e => dist e.1 e.2) = S.image f := by
    simp only [hmap,map_eq_image,image_image,Function.comp_def,pairEmbedding,f]
  have hs (e : V × V) : (f e)^2 = labels P e := metric_sq _ _
  have hp (e e' : V × V) : f e = f e' ↔ labels P e = labels P e' := by
    rw [← hs e, ← hs e']
    constructor
    · intro h
      rw [h]
    · intro h
      have h₁ : 0 ≤ f e := dist_nonneg
      have h₂ : 0 ≤ f e' := dist_nonneg
      calc
        f e = Real.sqrt ((f e)^2) := (Real.sqrt_sq h₁).symm
        _ = Real.sqrt ((f e')^2) := congrArg Real.sqrt h
        _ = f e' := Real.sqrt_sq h₂
  have hc : Fintype.card V = A.card := Fintype.card_coe A
  have hle : (rareLabels S f (2 * Fintype.card V)).card ≤
      (rareDistances A).card := by
    apply card_le_card
    intro d hd
    obtain ⟨hreal,hbound⟩ := mem_filter.mp hd
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp hreal
    have hne : i ≠ j := (mem_filter.mp hij).2
    have hrev : (j,i) ∈ S := mem_filter.mpr ⟨mem_univ _,hne.symm⟩
    have hrevLabel : f (j,i) = d := by
      change dist j.val i.val = d
      rw [dist_comm]
      exact he
    have hdiff : (i,j) ≠ (j,i) := fun h => hne (congrArg Prod.fst h)
    have hsub : ({(i,j),(j,i)} : Finset (V × V)) ⊆
        S.filter (fun e => f e = d) := by
      intro e he'
      simp only [mem_insert,mem_singleton] at he'
      rcases he' with rfl | rfl
      · exact mem_filter.mpr ⟨hij,he⟩
      · exact mem_filter.mpr ⟨hrev,hrevLabel⟩
    have htwo : 2 ≤ multiplicity S f d := by
      have hh := card_le_card hsub
      simpa [multiplicity,hdiff] using hh
    rw [hc] at hbound
    apply mem_filter.mpr
    refine ⟨himage.symm ▸ hreal, ?_⟩
    rw [hfiber]
    constructor <;> omega
  change (rareLabels S (labels P) (2 * Fintype.card V)).card ≤ _
  exact (FiniteRareTransfer.rare_card_le S (labels P) f
    (2 * Fintype.card V) hp).trans hle

/-- A prime-field bound at a fixed cardinality yields the corresponding
canonical Euclidean bound, conditional on simultaneous specialization.
The prime bound is required only for nonisotropic configurations. -/
theorem canonical_from_large_primes (A : Finset Plane) (B R : ℕ)
    (specialize : ∀ (I V : Type) [Fintype I] [Fintype V]
      (P : I → V → Fin 2 → ℝ) (b : ℕ),
      ∃ p : ℕ, b < p ∧ p.Prime ∧ ∃ Q : I → V → Fin 2 → ZMod p,
        ∀ a b : I, ∀ i j k l : V,
          sq (Q a) i j = sq (Q b) k l ↔ sq (P a) i j = sq (P b) k l)
    (bound : ∀ (V : Type) [Fintype V], Fintype.card V = A.card →
      ∀ p : ℕ, B < p → p.Prime → ∀ Q : V → Fin 2 → ZMod p,
        (∀ i j, i ≠ j → sq Q i j ≠ 0) → R ≤ planeRareCount Q) :
    R ≤ (rareDistances A).card := by
  classical
  let V := {x : Plane // x ∈ A}
  let P : V → Fin 2 → ℝ := fun i k => i.val k
  have hn (i j : V) (hne : i ≠ j) : sq P i j ≠ 0 := by
    change (i.val 0-j.val 0)^2+(i.val 1-j.val 1)^2 ≠ 0
    rw [← metric_sq]
    exact pow_ne_zero 2 (dist_pos.mpr (fun eq => hne (Subtype.ext eq))).ne'
  have hc : Fintype.card V = A.card := Fintype.card_coe A
  have h := FiniteRareTransfer.lower_bound_from_large_primes V B R
    (fun I _ U b => specialize I V U b) (bound V hc) P hn
  exact h.trans (indexed_le_canonical A)

/-- The same cardinality-wise bound transfers to the exact OMA infimum.
An explicit n-site Euclidean set witnesses nonemptiness of the infimum
domain, including n=0. -/
theorem minRareCount_ge_of_bound (n R : ℕ)
    (bound : ∀ A : Finset Plane, A.card = n → R ≤ (rareDistances A).card) :
    R ≤ minRareCount n := by
  classical
  let f : ℕ ↪ Plane := ⟨fun i => !₂[(i : ℝ),0], by
    intro i j h
    have hh := congrArg (fun x : Plane => x 0) h
    have he : (i : ℝ) = (j : ℝ) := by simpa using hh
    exact_mod_cast he⟩
  let A := (range n).map f
  have hA : A.card = n := by simp [A]
  unfold minRareCount
  apply le_csInf
  · exact ⟨(rareDistances A).card,A,hA,rfl⟩
  · rintro k ⟨C,hC,rfl⟩
    exact bound C hC

end
end Erdos132.CanonicalPrimeTransfer

#print axioms Erdos132.CanonicalPrimeTransfer.indexed_le_canonical
#print axioms Erdos132.CanonicalPrimeTransfer.canonical_from_large_primes
#print axioms Erdos132.CanonicalPrimeTransfer.minRareCount_ge_of_bound
