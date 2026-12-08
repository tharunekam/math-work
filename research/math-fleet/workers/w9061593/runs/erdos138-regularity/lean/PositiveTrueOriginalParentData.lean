import ChooseCoarseOriginalPlanarPair

open scoped BigOperators
open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- For every genuinely marked package, positive density, the full
affine frequency dictionary and the anchor slope hold on the very same
pair of physical cells of one global prime partition. -/
theorem positive_true_original_parent_data {I : Type} {p pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes) (v u s : ℕ) (r η : ℝ) (ep : 0<η) (sp : 1≤s)
    (packages : List (TruePhysicalChartPackage 0 p I pOut)) (g : ∀ c ∈ packages, c.genuine A F axes v r)
    (mass : ∀ c ∈ packages, u≤c.sites.card) (hfloor : η*(p:ℝ)≤v) (vfloor : η*(p:ℝ)*p≤u)
    (anchorLaws : ∀ c ∈ packages, IsAddFreimanHom 6
      ((originalAnchorHeights A c.origin : Finset (ZMod p)) : Set (ZMod p)) Set.univ (F c.origin)) :
    let P := pooledPhysicalFrequencyModels packages
    let T := uniformFreimanRank η s
    let R := max 1 (((P.length+packages.length:ℕ):ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    1≤η*(4:ℝ)^s → ∀ C : ℕ, 96≤C → (4*C)^2≤p → 64*R*Real.log (64/ρ)≤Real.log (p:ℝ) →
    ∃ (q : ZMod p) (K : ℕ), q≠0 ∧ 0<K ∧ Real.exp (Real.log (p:ℝ)/(64*R))≤2*(K:ℝ) ∧
      ∀ j : Fin packages.length, let c := packages.get j
      ∀ δ : ℝ, δ*((p*p:ℕ):ℝ)≤c.sites.card →
      ∃ (H W : ℕ) (x₀ y₀ : ZMod p) (S : Finset (Fin H × Fin W)),
        K≤H ∧ K≤W ∧ 96*(q.val*H)≤p ∧ δ*((H*W:ℕ):ℝ)≤S.card ∧
        (∀ w, w ∈ S ↔ (originalOneCoordinate (x₀+w.1.val • q),y₀+w.2.val • q) ∈ c.sites) ∧
        ∃ (a b : Fin P.length → ZMod p) (A₀ U : I → ZMod pOut),
          (∀ (t : Fin H) z, (originalOneCoordinate (x₀+t.val • q),z) ∈ c.sites →
            ∀ χ ∈ c.generators (originalOneCoordinate (x₀+t.val • q)-c.origin), ∃ i,
              AddChar.zmodAddEquiv.symm χ=a i+t.val • b i) ∧
          ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights A c.origin →
            F c.origin (y₀+k.val • q)=A₀+k.val • U := by
  classical
  intro P T R ρ power C Cfloor Csize room
  obtain ⟨step,K,len,_,qn,kp,width,shape,bij,anchors,slope,intercept,modes⟩ :=
    straighten_true_frequencies_and_anchors A F axes oriented v u s r η ep sp packages g mass
      hfloor vfloor anchorLaws power C (by omega) Csize room
  let q : ZMod p := step
  refine ⟨q,K,qn,kp,width,?_⟩
  intro j c δ whole
  obtain ⟨h,v',S,dense,marks⟩ := choose_coarse_original_planar_pair q len bij c.sites whole
  let x₀ := q*((h.val*K:ℕ):ZMod p)
  let y₀ := q*((v'.val*K:ℕ):ZMod p)
  have rep : q.val≤step := by
    change ((step:ZMod p)).val≤step
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  have drift : 96*(q.val*len h)≤p :=
    (Nat.mul_le_mul Cfloor (Nat.mul_le_mul_right (len h) rep)).trans (shape h).2.1
  obtain ⟨U,anch⟩ := anchors j
  obtain ⟨A₀,vertical⟩ := anch v'
  refine ⟨len h,len v',x₀,y₀,S,(shape h).1,(shape v').1,drift,dense,marks,
    fun i => intercept i h,slope,A₀,U,?_,?_⟩
  · intro t z here χ active
    have eval : (step:ZMod p)*((h.val*K+t.val:ℕ):ZMod p)=x₀+t.val • q := by
      dsimp only [x₀,q]
      rw [Nat.cast_add,mul_add,nsmul_eq_mul,mul_comm (step:ZMod p) (t.val:ZMod p)]
    have all := modes c (List.get_mem packages j) h t z
    simpa only [eval] using all
      (by simpa only [eval] using here) χ (by simpa only [eval] using active)
  · intro k actual
    have eval : (step:ZMod p)*((v'.val*K+k.val:ℕ):ZMod p)=y₀+k.val • q := by
      dsimp only [y₀,q]
      rw [Nat.cast_add,mul_add,nsmul_eq_mul,mul_comm (step:ZMod p) (k.val:ZMod p)]
    have term := vertical k
    simpa only [eval] using term (by simpa only [eval] using actual)

end E138Regularity.PhysicalProbeSampling
