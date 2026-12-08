import PoolTruePhysicalFrequencyModels
import CompleteSparseFamilyPrimeCover

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalOneCoordinate {p : ℕ} (x : ZMod p) : Fin 1 → ZMod p := fun _ => x

/-- In the first horizontal dimension, one common disjoint prime-field
partition supplies a fixed list of affine frequency laws for all original
packages. The list covers every genuine generator at every retained height. -/
theorem straighten_pooled_planar_frequencies {I : Type*} {p pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes) (v s : ℕ) (r : ℝ) (vp : 0<v) (sp : 1≤s)
    (packages : List (TruePhysicalChartPackage 0 p I pOut)) (trueModels : ∀ c ∈ packages, c.genuine A F axes v r) :
    let P := pooledPhysicalFrequencyModels packages
    let η : ℝ := (v:ℝ)/p
    let T := uniformFreimanRank η s
    let R := max 1 ((P.length:ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    1≤η*(4:ℝ)^s → ∀ C : ℕ, 0<C → (4*C)^2≤p → 64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
    ∃ (q K : ℕ) (len : Fin (p/K) → ℕ), 0<q ∧ (q:ZMod p) ≠ 0 ∧ 0<K ∧
      Real.exp (Real.log (p:ℝ)/(64*R)) ≤ 2*(K:ℝ) ∧
      (∀ b, K≤len b ∧ C*(q*len b)≤p ∧ b.val*K+len b≤p) ∧
      Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) => (q:ZMod p)*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∃ (slope : Fin P.length → ZMod p) (intercept : Fin P.length → Fin (p/K) → ZMod p),
        ∀ c ∈ packages, ∀ b (j : Fin (len b)) z,
          let x := originalOneCoordinate ((q:ZMod p)*((b.val*K+j.val:ℕ):ZMod p))
          (x,z) ∈ c.sites → ∀ χ ∈ c.generators (x-c.origin), ∃ i,
            AddChar.zmodAddEquiv.symm χ = intercept i b+j.val • slope i := by
  classical
  intro P η T R ρ power C cp size space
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
  have pos : 0<η := div_pos (by exact_mod_cast vp) pp
  have density' (i : Fin P.length) : η≤density (D i) := by
    rw [density_eq_card,ZMod.card,show (D i).card=(P.get i).1.card from card_image_of_injective _ one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (laws (P.get i) (List.get_mem P i)).1) pp.le
  obtain ⟨_,partition⟩ := complete_sparse_family_prime_cover D f relation pos s sp power
  obtain ⟨q,K,len,qp,nz,kp,wide,shape,bij,aff⟩ := partition C cp size (by simpa only [Fintype.card_fin] using space)
  choose slope intercept modes using fun i => aff i (density' i)
  refine ⟨q,K,len,qp,nz,kp,by simpa only [Fintype.card_fin] using wide,shape,bij,slope,intercept,?_⟩
  intro c hc b j z x site χ hχ
  obtain ⟨w,hw,hx,eq⟩ := covered c hc x z site χ hχ
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  refine ⟨i,eq.symm.trans ?_⟩
  rw [←hi]
  exact modes i b j ((domain i _).mpr (hi.symm ▸ hx))

end E138Regularity.PhysicalProbeSampling
