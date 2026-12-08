import PositiveOriginalPlanarBiaffineRectangle
import OriginalVectorPlanarChart
import OriginalPlanarRankEnvelope

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A vector-valued physical parent with separately Freiman horizontal fibers and genuine jointly affine vertical rows gives simultaneous biaffine agreement on original marked sites. All output coordinates use one common model label. -/
theorem vector_positive_original_planar_stage {I : Type} {p out P W H B : ℕ}
    [Fact p.Prime] [Fact out.Prime] [Fact P.Prime]
    [Nonempty (Fin H)] (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → I → ZMod out)
    (base : Fin 2 → ZMod p) (q : ZMod p) (qn : q≠0) (oldDrift : 48*(q.val*W)≤p)
    (S : Finset (Fin W × Fin H)) (height : H≤out) (fits : W≤P) (wrap : 6*(W-1)<P)
    (h T u : ℕ) (up : 0<u) (budget : H*H*u≤h*(h-1)*T) {δ η : ℝ} (dp : 0<δ) (ep : 0<η)
    (pairMass : η*(P:ℝ)*H≤(u:ℝ)) (mass : δ*((W*H:ℕ):ℝ)≤S.card) (host : P≤24*W)
    (loss : ((W*(h-1)+T:ℕ):ℝ)≤δ*((W*H:ℕ):ℝ)/4)
    (r C : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) (cp : 0<C) (cap : (4*C)^2≤P)
    (cost : 192≤δ*C) (vfit : P≤C*H) (hfit : P≤C*W) :
    let parent := fun w : Fin W × Fin H =>
      (![base 0+q*(w.1.val:ZMod p),base 1+q*(w.2.val:ZMod p)] : Fin 2 → ZMod p)
    let U := uniformFreimanRank η r
    let N := W*H/u
    let R := max 1 ((N:ℝ)*(U:ℝ))
    let ρ := min 1 (η/(8*max 1 (U:ℝ)))
    (∀ w ∈ S, parent w ∈ A) →
    (∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A} Set.univ
      (fun x => ξ ![x,y])) →
    (∀ k : Fin W, ∃ a b : I → ZMod out, ∀ y, (k,y) ∈ S → ∀ i, ξ (parent (k,y)) i=a i+(y.val:ZMod out)*b i) →
    64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (P:ℝ)/(64*R)) →
    ∃ Γ : OriginalVectorPlanarChart p out B A ξ (δ/48), Γ.J≤N := by
  classical
  intro parent U N R ρ actual hLaw vLaw room target
  let D : Set (ZMod p × Fin H) := {w | (![w.1,base 1+q*(w.2.val:ZMod p)] : Fin 2 → ZMod p) ∈ A}
  let F (x : ZMod p) (y : Fin H) := ξ ![x,base 1+q*(y.val:ZMod p)]
  have h6 (y : Fin H) : IsAddFreimanHom 6 {x : ZMod p | (x,y) ∈ D} Set.univ (fun x => F x y) :=
    hLaw (base 1+q*(y.val:ZMod p))
  have smul (k : ℕ) : k • q=q*(k:ZMod p) := by rw [nsmul_eq_mul,mul_comm]
  have inside (w) (hw : w ∈ S) : (base 0+w.1.val • q,w.2) ∈ D := by
    rw [smul]
    exact actual w hw
  have rows (k : Fin W) : ∃ a b : I → ZMod out, ∀ y, (k,y) ∈ S → ∀ v,
      F (base 0+k.val • q) y v=a v+(y.val:ZMod out)*b v := by
    simpa only [F,parent,smul] using vLaw k
  obtain ⟨J,count,stage⟩ := positive_original_planar_biaffine_rectangle D F (base 0) q S
    inside h6 rows h T u up height fits wrap budget ep dp pairMass mass host loss r rp power
  have jn : J≤N := (Nat.le_div_iff_mul_le up).mpr
    (count.trans (by simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ S))
  obtain ⟨size,scale⟩ := original_planar_rank_envelope (r:=r) ep (Fact.out : P.Prime).pos jn
  obtain ⟨d,K,w,h₁,x₀,y₀,marks,jp,step,kp,wide,span,wl,wh,hl,hh,_,dense,_,_,c₀,c₁,c₂,c₃,onMarks⟩ :=
    stage C cp cap cost vfit (size room)
  have width : B≤K := by
    have bound := (target.trans scale).trans wide
    exact_mod_cast (by linarith only [bound] : (B:ℝ)≤K)
  have reuse : d*K≤W := Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_left C (Nat.mul_le_mul_left d wl)).trans span).trans hfit) cp
  obtain ⟨Γ,number⟩ := vector_original_planar_physical_lift A ξ base q qn step kp
    width reuse oldDrift wl wh hl hh S marks x₀ y₀ dense jp c₀ c₁ c₂ c₃ actual (by
      intro z hz
      obtain ⟨w,hw,sx,sy,j,good⟩ := onMarks z hz
      refine ⟨w,hw,sx,sy,j,?_⟩
      simpa only [F,parent,smul] using good)
  exact ⟨Γ,number.le.trans jn⟩

end E138Regularity.PhysicalProbeSampling
