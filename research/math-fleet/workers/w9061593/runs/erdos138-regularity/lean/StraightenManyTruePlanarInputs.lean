import ExtractTruePlanarLineFamilies

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- All genuine packages from possibly unrelated original planar
functions share their initial prime partition. Each true generator and
each true vector anchor is associated with its own original function
and its own marked domain. -/
theorem straighten_many_true_planar_inputs {I : Type} {p m pOut : ℕ} [Fact p.Prime]
    (A : Fin m → Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : Fin m → (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes) (v u s : ℕ) (r η : ℝ) (ep : 0<η) (sp : 1≤s)
    (packages : Fin m → List (TruePhysicalChartPackage 0 p I pOut))
    (trueModels : ∀ i c, c ∈ packages i → c.genuine (A i) (F i) axes v r)
    (mass : ∀ i c, c ∈ packages i → u≤c.sites.card) (horizontal : η*(p:ℝ)≤v) (vertical : η*(p:ℝ)*p≤u)
    (anchorLaws : ∀ i c, c ∈ packages i → IsAddFreimanHom 6
      ((originalAnchorHeights (A i) c.origin : Finset (ZMod p)) : Set (ZMod p)) Set.univ (F i c.origin)) :
    let P := fun i => pooledPhysicalFrequencyModels (packages i)
    let T := uniformFreimanRank η s
    let R := max 1 ((((∑ i, (P i).length)+(∑ i, (packages i).length):ℕ):ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    1≤η*(4:ℝ)^s → ∀ C : ℕ, 0<C → (4*C)^2≤p → 64*R*Real.log (64/ρ)≤Real.log (p:ℝ) →
    ∃ (q K : ℕ) (len : Fin (p/K) → ℕ), 0<q ∧ (q:ZMod p)≠0 ∧ 0<K ∧
      Real.exp (Real.log (p:ℝ)/(64*R))≤2*(K:ℝ) ∧
      (∀ b, K≤len b ∧ C*(q*len b)≤p ∧ b.val*K+len b≤p) ∧
      Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) => (q:ZMod p)*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      (∀ i (j : Fin (packages i).length), ∃ slope : I → ZMod pOut, ∀ b, ∃ base : I → ZMod pOut, ∀ t : Fin (len b),
        let y := (q:ZMod p)*((b.val*K+t.val:ℕ):ZMod p)
        y ∈ originalAnchorHeights (A i) ((packages i).get j).origin →
          F i ((packages i).get j).origin y=base+t.val • slope) ∧
      ∃ (slope : ∀ i, Fin (P i).length → ZMod p)
        (intercept : ∀ i, Fin (P i).length → Fin (p/K) → ZMod p),
        ∀ i c, c ∈ packages i → ∀ b (j : Fin (len b)) z,
          let x := originalOneCoordinate ((q:ZMod p)*((b.val*K+j.val:ℕ):ZMod p))
          (x,z) ∈ c.sites → ∀ χ ∈ c.generators (x-c.origin), ∃ k,
            AddChar.zmodAddEquiv.symm χ=intercept i k b+j.val • slope i k := by
  classical
  intro P T R ρ power C cp cap space
  choose D f rows anchors seen using fun i =>
    extract_true_planar_line_families (A i) (F i) axes oriented v u r η (packages i)
      (trueModels i) (mass i) horizontal vertical (anchorLaws i)
  let X := (i : Fin m) × Fin (P i).length
  let Y := (i : Fin m) × Fin (packages i).length
  have cx : Fintype.card X=∑ i, (P i).length := by simp [X,Fintype.card_sigma]
  have cy : Fintype.card Y=∑ i, (packages i).length := by simp [Y,Fintype.card_sigma]
  obtain ⟨q,K,len,qp,nz,kp,wide,shape,bij,linear,verticalModel⟩ := joint_finite_horizontal_and_anchor_cover
    (fun z : X => D z.1 z.2) (fun z : X => f z.1 z.2)
    (fun z : Y => originalAnchorHeights (A z.1) ((packages z.1).get z.2).origin)
    (fun z : Y => F z.1 ((packages z.1).get z.2).origin)
    (fun z => (rows z.1 z.2).1) (fun z => (anchors z.1 z.2).1) ep
    (fun z => (rows z.1 z.2).2) (fun z => (anchors z.1 z.2).2) s C sp power cp cap
    (by simpa only [cx,cy] using space)
  choose slope intercept onCell using linear
  refine ⟨q,K,len,qp,nz,kp,?_,shape,bij,fun i j => verticalModel ⟨i,j⟩,
    fun i k => slope ⟨i,k⟩,fun i k => intercept ⟨i,k⟩,?_⟩
  · simpa only [cx,cy] using wide
  intro i c hc b j z x site χ hχ
  obtain ⟨k,hit,eq⟩ := seen i c hc _ z site χ hχ
  exact ⟨k,eq.trans (onCell (⟨i,k⟩ : X) b j hit)⟩

end E138Regularity.PhysicalProbeSampling
