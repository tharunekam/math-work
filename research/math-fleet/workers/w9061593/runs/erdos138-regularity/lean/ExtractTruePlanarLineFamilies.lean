import StraightenTrueFrequenciesAndAnchors

open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Produce the actual one-dimensional spectral inputs of one planar
function before any partition is chosen. Every original active
frequency is covered by some genuine horizontal domain, and every
original package anchor has the required independent height mass. -/
theorem extract_true_planar_line_families {I : Type} {p pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes) (v u : ℕ) (r η : ℝ)
    (packages : List (TruePhysicalChartPackage 0 p I pOut)) (trueModels : ∀ c ∈ packages, c.genuine A F axes v r)
    (mass : ∀ c ∈ packages, u≤c.sites.card) (horizontal : η*(p:ℝ)≤v) (vertical : η*(p:ℝ)*p≤u)
    (anchorLaws : ∀ c ∈ packages, IsAddFreimanHom 6 ((originalAnchorHeights A c.origin : Finset (ZMod p)) : Set (ZMod p))
      Set.univ (F c.origin)) :
    let P := pooledPhysicalFrequencyModels packages
    ∃ (D : Fin P.length → Finset (ZMod p)) (f : Fin P.length → ZMod p → ZMod p),
      (∀ i, IsAddFreimanHom 6 (D i : Set (ZMod p)) Set.univ (f i) ∧ η≤density (D i)) ∧
      (∀ i : Fin packages.length, IsAddFreimanHom 6
        ((originalAnchorHeights A (packages.get i).origin : Finset (ZMod p)) : Set (ZMod p))
        Set.univ (F (packages.get i).origin) ∧ η≤density (originalAnchorHeights A (packages.get i).origin)) ∧
      ∀ c ∈ packages, ∀ x z, (originalOneCoordinate x,z) ∈ c.sites →
        ∀ χ ∈ c.generators (originalOneCoordinate x-c.origin), ∃ i,
          x ∈ D i ∧ AddChar.zmodAddEquiv.symm χ=f i x := by
  classical
  intro P
  let eval : (Fin 1 → ZMod p) → ZMod p := fun x => x 0
  have left (w : Fin 1 → ZMod p) : originalOneCoordinate (eval w)=w := by
    funext j
    exact congrArg w (Subsingleton.elim 0 j)
  have one : Function.Injective eval := fun x y eq => (left x).symm.trans ((congrArg originalOneCoordinate eq).trans (left y))
  let D (i : Fin P.length) := (P.get i).1.image eval
  let f (i : Fin P.length) (t : ZMod p) := (P.get i).2 (originalOneCoordinate t)
  have domain (i : Fin P.length) (x : ZMod p) : x ∈ D i ↔ originalOneCoordinate x ∈ (P.get i).1 := by
    constructor
    · rintro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      simpa only [left] using hw
    · intro hw
      exact mem_image.mpr ⟨originalOneCoordinate x,hw,rfl⟩
  obtain ⟨_,laws,covered⟩ := pool_true_physical_frequency_models A F axes oriented v r packages trueModels
  have update (t : ZMod p) : Function.update (0 : Fin 1 → ZMod p) 0 t=originalOneCoordinate t := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [originalOneCoordinate]
  have relation (i : Fin P.length) : IsAddFreimanHom 6 (D i : Set (ZMod p)) Set.univ (f i) := by
    have idom : (D i : Set (ZMod p))={t | originalOneCoordinate t ∈ (P.get i).1} := Set.ext (domain i)
    simpa only [idom,update,f] using (laws (P.get i) (List.get_mem P i)).2 0 0
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have dx (i : Fin P.length) : η≤density (D i) := by
    rw [density_eq_card,ZMod.card,show (D i).card=(P.get i).1.card from card_image_of_injective _ one]
    exact (le_div_iff₀ pp).mpr (horizontal.trans (by exact_mod_cast (laws (P.get i) (List.get_mem P i)).1))
  let anc (i : Fin packages.length) := originalAnchorHeights A (packages.get i).origin
  have dy (i : Fin packages.length) : η≤density (anc i) := by
    let c := packages.get i
    have cap := (original_anchor_height_mass A F axes v r c (trueModels c (List.get_mem packages i))).2
    have size' : u≤p*(anc i).card := (mass c (List.get_mem packages i)).trans
      (by simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_one] using cap)
    have real : (u:ℝ)≤(p:ℝ)*(anc i).card := by exact_mod_cast size'
    rw [density_eq_card,ZMod.card]
    apply (le_div_iff₀ pp).mpr
    by_contra! bad
    have h := mul_lt_mul_of_pos_right bad pp
    nlinarith only [h,real,vertical]
  refine ⟨D,f,fun i => ⟨relation i,dx i⟩,
    fun i => ⟨anchorLaws _ (List.get_mem packages i),dy i⟩,?_⟩
  intro c hc x z site χ hχ
  obtain ⟨w,hw,hx,eq⟩ := covered c hc (originalOneCoordinate x) z site χ hχ
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  refine ⟨i,(domain i x).mpr ?_,?_⟩
  · simpa only [hi] using hx
  · simpa only [f,hi] using eq.symm

end E138Regularity.PhysicalProbeSampling
